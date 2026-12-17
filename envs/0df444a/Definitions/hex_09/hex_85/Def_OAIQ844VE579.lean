-- Prove2me | Definitions.hex_09.hex_85.Def_OAIQ844VE579
-- name    : OAIQ844VE579
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-17T07:18:26.986586+00:00
-- url     : https://prove2.me/theorems/098588b8-604a-5241-bc5c-bb9ff7723def
-- title:
--   Definitions bundle OAIQ844VE579 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 638 declarations of OpenAI's Lean: 287 definitions and 351 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_2689_1_100`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_2689_1_101`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_2689_1_102`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_2689_1_103`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_2689_1_104`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_2689_1_105`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_2689_1_106`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_2689_1_107`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_2689_1_108`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_2689_1_109`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_2689_1_110`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_2689_1_111`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_2689_1_112`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_2689_1_113`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_2689_1_114`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_2689_1_116`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_2689_1_117`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_2689_1_118`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_2689_1_119`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_2689_1_121`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_2689_1_123`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_2689_1_125`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_2689_1_126`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_2689_1_127`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_2689_1_128`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_2689_1_129`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_2689_1_130`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_2689_1_131`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_2689_1_132`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_2689_1_133`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_2689_1_134`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_2689_1_135`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_2689_1_136`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_2689_1_138`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_2689_1_139`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_2689_1_140`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_2689_1_141`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_2689_1_143`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_2689_1_144`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_2689_1_145` and 247 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Obstruction_NetworkExistence`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/NetworkExistence.lean), [`EffectiveVojta_Obstruction_TranslationPath`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/TranslationPath.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE568` and `OAIQ844VE575` of this split.
--
--   **Imported by** (directly, in this split): the bundle `OAIQ844VE585`.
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
import Definitions.hex_94.hex_76.Def_OAIQ844VE568
import Definitions.hex_a1.hex_73.Def_OAIQ844VE575

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_TranslationPath
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0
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

variable {C : Setup P} {L v : ℝ} {b : Pad C L} {e : ℕ}

@[reducible] noncomputable def ec86419_2359_1_762 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec86419_2359_1_754

@[reducible] noncomputable def ec86419_2359_1_764 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec86419_2359_1_754

@[reducible] noncomputable def ec86419_2359_1_767 :
    Nat :=
  ec86419_2359_1_762 (nat_lit 1)

@[reducible] noncomputable def ec86419_2359_1_776 :
    Nat :=
  ec86419_2359_1_764 (nat_lit 1)

@[reducible] noncomputable def ec86419_2359_1_789 :
    Nat :=
  ec86419_2359_1_762 ec86419_2359_1_4

@[reducible] noncomputable def ec86419_2359_1_791 :
    Nat :=
  Nat.add (nat_lit 0) ec86419_2359_1_767

@[reducible] noncomputable def ec86419_2359_1_794 :
    Nat :=
  Nat.mul (nat_lit 69) ec86419_2359_1_776

@[reducible] noncomputable def ec86419_2359_1_796 :
    Nat :=
  ec86419_2359_1_764 ec86419_2359_1_4

@[reducible] noncomputable def ec86419_2359_1_806 :
    Nat :=
  ec86419_2359_1_762 ec86419_2359_1_74

@[reducible] noncomputable def ec86419_2359_1_812 :
    Nat :=
  ec86419_2359_1_764 ec86419_2359_1_74

@[reducible] noncomputable def ec86419_2359_1_823 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 437390)) ec86419_2359_1_791

@[reducible] noncomputable def ec86419_2359_1_828 :
    Nat :=
  Nat.mul (nat_lit 100) ec86419_2359_1_806

@[reducible] noncomputable def ec86419_2359_1_836 :
    Nat :=
  Nat.mul (nat_lit 594) ec86419_2359_1_812

@[reducible] noncomputable def ec86419_2359_1_838 :
    Nat :=
  Nat.mul (nat_lit 8) ec86419_2359_1_806

@[reducible] noncomputable def ec86419_2359_1_839 :
    Nat :=
  ec86419_2359_1_762 ec86419_2359_1_163

@[reducible] noncomputable def ec86419_2359_1_842 :
    Nat :=
  ec86419_2359_1_764 ec86419_2359_1_163

@[reducible] noncomputable def ec86419_2359_1_849 :
    Nat :=
  ec86419_2359_1_764 ec86419_2359_1_238

@[reducible] noncomputable def ec86419_2359_1_857 :
    Nat :=
  ec86419_2359_1_762 ec86419_2359_1_238

@[reducible] noncomputable def ec86419_2359_1_883 :
    Nat :=
  ec86419_2359_1_764 ec86419_2359_1_391

@[reducible] noncomputable def ec86419_2359_1_886 :
    Nat :=
  ec86419_2359_1_762 ec86419_2359_1_391

@[reducible] noncomputable def ec86419_2359_1_909 :
    Nat :=
  ec86419_2359_1_764 ec86419_2359_1_473

@[reducible] noncomputable def ec86419_2359_1_910 :
    Nat :=
  ec86419_2359_1_762 ec86419_2359_1_473

@[reducible] noncomputable def ec86419_2359_1_921 :
    Nat :=
  ec86419_2359_1_764 ec86419_2359_1_515

@[reducible] noncomputable def ec86419_2359_1_924 :
    Nat :=
  ec86419_2359_1_762 ec86419_2359_1_515

@[reducible] noncomputable def ec86419_2359_1_937 :
    Nat :=
  ec86419_2359_1_762 ec86419_2359_1_527

@[reducible] noncomputable def ec86419_2359_1_949 :
    Nat :=
  ec86419_2359_1_764 ec86419_2359_1_561

@[reducible] noncomputable def ec86419_2359_1_952 :
    Nat :=
  ec86419_2359_1_762 ec86419_2359_1_561

@[reducible] noncomputable def ec86419_2359_1_960 :
    Nat :=
  ec86419_2359_1_764 ec86419_2359_1_579

@[reducible] noncomputable def ec86419_2359_1_961 :
    Nat :=
  ec86419_2359_1_762 ec86419_2359_1_579

@[reducible] noncomputable def ec86419_2359_1_978 :
    Nat :=
  ec86419_2359_1_762 ec86419_2359_1_617

@[reducible] noncomputable def ec86419_2359_1_982 :
    Nat :=
  ec86419_2359_1_764 ec86419_2359_1_617

@[reducible] noncomputable def ec86419_2359_1_986 :
    Nat :=
  Nat.mul (nat_lit 220) ec86419_2359_1_961

@[reducible] noncomputable def ec86419_2359_1_993 :
    Nat :=
  Nat.mul (nat_lit 300) ec86419_2359_1_960

@[reducible] noncomputable def ec86419_2359_1_1012 :
    Nat :=
  ec86419_2359_1_764 ec86419_2359_1_654

@[reducible] noncomputable def ec86419_2359_1_1018 :
    Nat :=
  ec86419_2359_1_762 ec86419_2359_1_654

@[reducible] noncomputable def ec86419_2359_1_1037 :
    Nat :=
  ec86419_2359_1_762 ec86419_2359_1_687

@[reducible] noncomputable def ec86419_2359_1_1038 :
    Nat :=
  ec86419_2359_1_764 ec86419_2359_1_687

@[reducible] noncomputable def ec86419_2359_1_1043 :
    Nat :=
  ec86419_2359_1_762 ec86419_2359_1_716

@[reducible] noncomputable def ec86419_2359_1_1045 :
    Nat :=
  ec86419_2359_1_764 ec86419_2359_1_716

@[reducible] noncomputable def ec86419_2359_1_1048 :
    Nat :=
  Nat.mul (nat_lit 6) ec86419_2359_1_1038

@[reducible] noncomputable def ec86419_2359_1_1054 :
    Nat :=
  ec86419_2359_1_764 ec86419_2359_1_744

@[reducible] noncomputable def ec86419_2359_1_1056 :
    Nat :=
  ec86419_2359_1_762 ec86419_2359_1_744

@[reducible] noncomputable def ec86419_2359_1_1064 :
    Nat :=
  Nat.mul (nat_lit 6) ec86419_2359_1_1054

@[reducible] noncomputable def ec86419_2359_1_1069 :
    Nat :=
  Nat.mul (nat_lit 256) ec86419_2359_1_1056

@[reducible] noncomputable def ec86419_2359_1_1119 :
    Nat :=
  Nat.add ec86419_2359_1_796 ec86419_2359_1_839

@[reducible] noncomputable def ec86419_2359_1_1121 :
    Nat :=
  Nat.add ec86419_2359_1_794 ec86419_2359_1_828

@[reducible] noncomputable def ec86419_2359_1_1153 :
    Nat :=
  ec86419_2359_1_40 ec86419_2359_1_1119

@[reducible] noncomputable def ec86419_2359_1_1154 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 6338)) ec86419_2359_1_1121

@[reducible] noncomputable def ec86419_2359_1_1168 :
    Nat :=
  Nat.add ec86419_2359_1_883 ec86419_2359_1_857

@[reducible] noncomputable def ec86419_2359_1_1173 :
    Nat :=
  ec86419_2359_1_40 ec86419_2359_1_1168

@[reducible] noncomputable def ec86419_2359_1_1182 :
    Nat :=
  Nat.add ec86419_2359_1_909 ec86419_2359_1_924

@[reducible] noncomputable def ec86419_2359_1_1191 :
    Nat :=
  Nat.add ec86419_2359_1_949 ec86419_2359_1_886

@[reducible] noncomputable def ec86419_2359_1_1194 :
    Nat :=
  Nat.add ec86419_2359_1_842 ec86419_2359_1_986

@[reducible] noncomputable def ec86419_2359_1_1196 :
    Nat :=
  ec86419_2359_1_15 ec86419_2359_1_1182

@[reducible] noncomputable def ec86419_2359_1_1199 :
    Nat :=
  Nat.add ec86419_2359_1_812 ec86419_2359_1_1037

@[reducible] noncomputable def ec86419_2359_1_1201 :
    Nat :=
  ec86419_2359_1_40 ec86419_2359_1_1191

@[reducible] noncomputable def ec86419_2359_1_1203 :
    Nat :=
  ec86419_2359_1_40 ec86419_2359_1_1194

@[reducible] noncomputable def ec86419_2359_1_1207 :
    Nat :=
  Nat.add ec86419_2359_1_849 ec86419_2359_1_1012

@[reducible] noncomputable def ec86419_2359_1_1208 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 191599)) ec86419_2359_1_1199

@[reducible] noncomputable def ec86419_2359_1_1211 :
    Nat :=
  Nat.add ec86419_2359_1_982 ec86419_2359_1_910

@[reducible] noncomputable def ec86419_2359_1_1212 :
    Nat :=
  Nat.add ec86419_2359_1_921 ec86419_2359_1_961

@[reducible] noncomputable def ec86419_2359_1_1215 :
    Nat :=
  ec86419_2359_1_15 ec86419_2359_1_1212

@[reducible] noncomputable def ec86419_2359_1_1216 :
    Nat :=
  ec86419_2359_1_15 ec86419_2359_1_1211

@[reducible] noncomputable def ec86419_2359_1_1220 :
    Nat :=
  Nat.add ec86419_2359_1_836 ec86419_2359_1_1069

@[reducible] noncomputable def ec86419_2359_1_1222 :
    Nat :=
  Nat.add ec86419_2359_1_993 ec86419_2359_1_952

@[reducible] noncomputable def ec86419_2359_1_1223 :
    Nat :=
  ec86419_2359_1_47 ec86419_2359_1_1220

@[reducible] noncomputable def ec86419_2359_1_1224 :
    Nat :=
  ec86419_2359_1_40 ec86419_2359_1_1222

@[reducible] noncomputable def ec86419_2359_1_1228 :
    Nat :=
  Nat.add ec86419_2359_1_1037 ec86419_2359_1_1018

@[reducible] noncomputable def ec86419_2359_1_1230 :
    Nat :=
  ec86419_2359_1_40 ec86419_2359_1_1228

@[reducible] noncomputable def ec86419_2359_1_1232 :
    Nat :=
  Nat.add ec86419_2359_1_1048 ec86419_2359_1_1045

@[reducible] noncomputable def ec86419_2359_1_1236 :
    Nat :=
  Nat.add ec86419_2359_1_1064 ec86419_2359_1_1043

@[reducible] noncomputable def ec86419_2359_1_1237 :
    Nat :=
  ec86419_2359_1_15 ec86419_2359_1_1236

@[reducible] noncomputable def ec86419_2359_1_1251 :
    Nat :=
  Nat.add ec86419_2359_1_1223 ec86419_2359_1_823

@[reducible] noncomputable def ec86419_2359_1_1252 :
    Nat :=
  Nat.add ec86419_2359_1_1207 ec86419_2359_1_937

@[reducible] noncomputable def ec86419_2359_1_1253 :
    Nat :=
  ec86419_2359_1_40 ec86419_2359_1_1252

@[reducible] noncomputable def ec86419_2359_1_1270 :
    Nat :=
  Nat.add ec86419_2359_1_1153 ec86419_2359_1_1173

@[reducible] noncomputable def ec86419_2359_1_1278 :
    Nat :=
  Nat.add ec86419_2359_1_1232 ec86419_2359_1_978

@[reducible] noncomputable def ec86419_2359_1_1280 :
    Nat :=
  ec86419_2359_1_15 ec86419_2359_1_1278

@[reducible] noncomputable def ec86419_2359_1_1294 :
    Nat :=
  Nat.add ec86419_2359_1_1154 ec86419_2359_1_1224

@[reducible] noncomputable def ec86419_2359_1_1298 :
    Nat :=
  Nat.add ec86419_2359_1_1196 ec86419_2359_1_1215

@[reducible] noncomputable def ec86419_2359_1_1301 :
    Nat :=
  Nat.add ec86419_2359_1_1203 ec86419_2359_1_1216

@[reducible] noncomputable def ec86419_2359_1_1323 :
    Nat :=
  Nat.add ec86419_2359_1_1208 ec86419_2359_1_1237

@[reducible] noncomputable def ec86419_2359_1_1335 :
    Nat :=
  Nat.add ec86419_2359_1_1201 ec86419_2359_1_1253

@[reducible] noncomputable def ec86419_2359_1_1345 :
    Nat :=
  Nat.add ec86419_2359_1_1280 ec86419_2359_1_1230

@[reducible] noncomputable def ec86419_2359_1_1358 :
    Nat :=
  Nat.add ec86419_2359_1_1251 ec86419_2359_1_1294

@[reducible] noncomputable def ec86419_2359_1_1363 :
    Nat :=
  Nat.add ec86419_2359_1_1270 ec86419_2359_1_1301

@[reducible] noncomputable def ec86419_2359_1_1388 :
    Nat :=
  Nat.add ec86419_2359_1_1298 ec86419_2359_1_1335

theorem ec86419_2359_1_1404 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6837164) ec86419_2359_1_754 (ec86419_2359_1_1390 P) ec86419_2359_1_754 (ec86419_2359_1_1390 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 6837164) ec86419_2359_1_754 (ec86419_2359_1_1390 P)

theorem ec86419_2359_1_1405 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6837164) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6837164) ec86419_2359_1_754 (ec86419_2359_1_1390 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6837164) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6837164) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6837164) ec86419_2359_1_754 (ec86419_2359_1_1390 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec86419_2359_1_754 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 6837164) ec86419_2359_1_754 (ec86419_2359_1_1390 P)

theorem ec86419_2359_1_1406 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6837164) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6837164) ec86419_2359_1_754 (ec86419_2359_1_1390 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6837164) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6837164) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6837164) ec86419_2359_1_754 (ec86419_2359_1_1390 P) d t :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 6837164) ec86419_2359_1_754 (ec86419_2359_1_1390 P)

theorem ec86419_2359_1_1407 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6837164) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6837164) ec86419_2359_1_754 (ec86419_2359_1_1390 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6837164) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6837164) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6837164) ec86419_2359_1_754 (ec86419_2359_1_1390 P)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec86419_2359_1_754 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 6837164) ec86419_2359_1_754 (ec86419_2359_1_1390 P)

theorem ec86419_2359_1_1408 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec86419_2359_1_1403 P) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec86419_2359_1_1403 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec86419_2359_1_1403 P)

theorem ec86419_2359_1_1409 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1403 P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1403 P) (Nat.mul (Nat.succ n) k) s :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec86419_2359_1_1403 P)

theorem ec86419_2359_1_1410 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec86419_2359_1_1403 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec86419_2359_1_1403 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec86419_2359_1_1403 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k l) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec86419_2359_1_1403 P)

theorem ec86419_2359_1_1411 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1403 P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1403 P) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1403 P) (Nat.add k l) (Bool.or s t) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec86419_2359_1_1403 P)

theorem ec86419_2359_1_1412 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec86419_2359_1_1403 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec86419_2359_1_1403 P) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1403 P) (Nat.add k l) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec86419_2359_1_1403 P)

theorem ec86419_2359_1_1413 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec86419_2359_1_1403 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec86419_2359_1_1403 P) y l → @Eq.{1} Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1403 P) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec86419_2359_1_1403 P)

theorem ec86419_2359_1_1414 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec86419_2359_1_1403 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec86419_2359_1_1403 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec86419_2359_1_1403 P)

theorem ec86419_2359_1_1415 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec86419_2359_1_1403 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec86419_2359_1_1403 P) y l → @Eq.{1} Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1403 P) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec86419_2359_1_1403 P)

theorem ec86419_2359_1_1416 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec86419_2359_1_1403 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec86419_2359_1_1403 P) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1403 P) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec86419_2359_1_1403 P)

theorem ec86419_2359_1_1417 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 10564680) ec86419_2359_1_229 (ec86419_2359_1_1070 P)) ec86419_2359_1_114 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec86419_2359_1_229 (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_1128 P (nat_lit 1) ec86419_2359_1_114 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 10564680)) (ec86419_2359_1_1382 P)

theorem ec86419_2359_1_1419 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 470391973879593566234300) ec86419_2359_1_468 (ec86419_2359_1_1268 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec86419_2359_1_606 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec86419_2359_1_468 ec86419_2359_1_349) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_1282 P ec86419_2359_1_349 (ec86419_2359_1_606 P) (ec86419_2359_1_1242 P) (ec86419_2359_1_1284 P)

theorem ec86419_2359_1_1420 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 470391973879593566234300) ec86419_2359_1_468 (ec86419_2359_1_1268 P) ec86419_2359_1_349 (ec86419_2359_1_1242 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_1285 P ec86419_2359_1_349 (ec86419_2359_1_606 P) (ec86419_2359_1_1242 P) (ec86419_2359_1_1284 P)

@[reducible] noncomputable def ec86419_2359_1_1421 :
    Nat :=
  Nat.add ec86419_2359_1_1345 ec86419_2359_1_1323

theorem ec86419_2359_1_1422 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec86419_2359_1_1403 P) ec86419_2359_1_577 ec86419_2359_1_806 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec86419_2359_1_1403 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec86419_2359_1_577) (Nat.mul n ec86419_2359_1_806) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_1408 P ec86419_2359_1_577 ec86419_2359_1_806

@[reducible] noncomputable def ec86419_2359_1_1426 :
    Nat :=
  Nat.add ec86419_2359_1_1358 ec86419_2359_1_1363

theorem ec86419_2359_1_1427 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 470391973879593566234300) ec86419_2359_1_468 (ec86419_2359_1_1268 P) ec86419_2359_1_298 (ec86419_2359_1_1200 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_1285 P ec86419_2359_1_298 (ec86419_2359_1_673 P) (ec86419_2359_1_1200 P) (ec86419_2359_1_1420 P)

@[reducible] noncomputable def ec86419_2359_1_1430 :
    Nat :=
  Nat.add ec86419_2359_1_1421 ec86419_2359_1_1388

theorem ec86419_2359_1_1432 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 470391973879593566234300) ec86419_2359_1_468 (ec86419_2359_1_1268 P) ec86419_2359_1_142 (ec86419_2359_1_1071 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_1285 P ec86419_2359_1_142 (ec86419_2359_1_609 P) (ec86419_2359_1_1071 P) (ec86419_2359_1_1427 P)

theorem ec86419_2359_1_1441 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 470391973879593566234300) ec86419_2359_1_468 (ec86419_2359_1_1268 P) ec86419_2359_1_102 ec86419_2359_1_788 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_1285 P ec86419_2359_1_102 (ec86419_2359_1_646 P) ec86419_2359_1_788 (ec86419_2359_1_1432 P)

theorem ec86419_2359_1_1444 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6837164) ec86419_2359_1_754 (ec86419_2359_1_1390 P) ec86419_2359_1_744 (ec86419_2359_1_1384 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_1406 P ec86419_2359_1_744 ec86419_2359_1_52 (ec86419_2359_1_1384 P) (ec86419_2359_1_1404 P)

theorem ec86419_2359_1_1445 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 470391973879593566234300) ec86419_2359_1_468 (ec86419_2359_1_1268 P) ec86419_2359_1_20 ec86419_2359_1_368 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_1285 P ec86419_2359_1_20 ec86419_2359_1_577 ec86419_2359_1_368 (ec86419_2359_1_1441 P)

theorem ec86419_2359_1_1447 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 470391973879593566234300) ec86419_2359_1_468 (ec86419_2359_1_1268 P)) ec86419_2359_1_114 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec86419_2359_1_468 (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_1281 P (nat_lit 1) ec86419_2359_1_114 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 470391973879593566234300)) (ec86419_2359_1_1445 P)

theorem ec86419_2359_1_1455 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6837164) ec86419_2359_1_754 (ec86419_2359_1_1390 P) ec86419_2359_1_716 (ec86419_2359_1_1380 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_1406 P ec86419_2359_1_716 ec86419_2359_1_54 (ec86419_2359_1_1380 P) (ec86419_2359_1_1444 P)

theorem ec86419_2359_1_1460 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6837164) ec86419_2359_1_754 (ec86419_2359_1_1390 P) ec86419_2359_1_687 (ec86419_2359_1_1361 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_1406 P ec86419_2359_1_687 ec86419_2359_1_53 (ec86419_2359_1_1361 P) (ec86419_2359_1_1455 P)

theorem ec86419_2359_1_1461 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6837164) ec86419_2359_1_754 (ec86419_2359_1_1390 P)) ec86419_2359_1_53 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec86419_2359_1_754 ec86419_2359_1_687) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_1407 P ec86419_2359_1_687 ec86419_2359_1_53 (ec86419_2359_1_1361 P) (ec86419_2359_1_1455 P)

theorem ec86419_2359_1_1465 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6837164) ec86419_2359_1_754 (ec86419_2359_1_1390 P) ec86419_2359_1_654 (ec86419_2359_1_1355 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_1406 P ec86419_2359_1_654 ec86419_2359_1_60 (ec86419_2359_1_1355 P) (ec86419_2359_1_1460 P)

theorem ec86419_2359_1_1470 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6837164) ec86419_2359_1_754 (ec86419_2359_1_1390 P) ec86419_2359_1_617 (ec86419_2359_1_1346 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_1406 P ec86419_2359_1_617 ec86419_2359_1_58 (ec86419_2359_1_1346 P) (ec86419_2359_1_1465 P)

theorem ec86419_2359_1_1474 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6837164) ec86419_2359_1_754 (ec86419_2359_1_1390 P)) (ec86419_2359_1_86 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec86419_2359_1_754 ec86419_2359_1_579) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_1407 P ec86419_2359_1_579 (ec86419_2359_1_86 P) (ec86419_2359_1_1341 P) (ec86419_2359_1_1470 P)

theorem ec86419_2359_1_1475 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6837164) ec86419_2359_1_754 (ec86419_2359_1_1390 P) ec86419_2359_1_579 (ec86419_2359_1_1341 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_1406 P ec86419_2359_1_579 (ec86419_2359_1_86 P) (ec86419_2359_1_1341 P) (ec86419_2359_1_1470 P)

theorem ec86419_2359_1_1479 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6837164) ec86419_2359_1_754 (ec86419_2359_1_1390 P) ec86419_2359_1_561 (ec86419_2359_1_1327 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_1406 P ec86419_2359_1_561 (ec86419_2359_1_596 P) (ec86419_2359_1_1327 P) (ec86419_2359_1_1475 P)

theorem ec86419_2359_1_1485 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6837164) ec86419_2359_1_754 (ec86419_2359_1_1390 P) ec86419_2359_1_527 (ec86419_2359_1_1296 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_1406 P ec86419_2359_1_527 (ec86419_2359_1_640 P) (ec86419_2359_1_1296 P) (ec86419_2359_1_1479 P)

theorem ec86419_2359_1_1486 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6837164) ec86419_2359_1_754 (ec86419_2359_1_1390 P) ec86419_2359_1_515 (ec86419_2359_1_1271 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_1406 P ec86419_2359_1_515 (ec86419_2359_1_167 P) (ec86419_2359_1_1271 P) (ec86419_2359_1_1485 P)

theorem ec86419_2359_1_1487 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6837164) ec86419_2359_1_754 (ec86419_2359_1_1390 P) ec86419_2359_1_473 (ec86419_2359_1_1238 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_1406 P ec86419_2359_1_473 ec86419_2359_1_692 (ec86419_2359_1_1238 P) (ec86419_2359_1_1486 P)

theorem ec86419_2359_1_1488 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6837164) ec86419_2359_1_754 (ec86419_2359_1_1390 P) ec86419_2359_1_391 (ec86419_2359_1_1226 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_1406 P ec86419_2359_1_391 (ec86419_2359_1_59 P) (ec86419_2359_1_1226 P) (ec86419_2359_1_1487 P)

theorem ec86419_2359_1_1493 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec86419_2359_1_1403 P) (ec86419_2359_1_135 P) ec86419_2359_1_857 → @Eq.{1} Real (ec86419_2359_1_135 P) (ec86419_2359_1_59 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1403 P) (Nat.add ec86419_2359_1_883 ec86419_2359_1_857) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_1415 P (ec86419_2359_1_59 P) (ec86419_2359_1_135 P) ec86419_2359_1_883 ec86419_2359_1_857 (ec86419_2359_1_1405 P ec86419_2359_1_391 (ec86419_2359_1_59 P) (ec86419_2359_1_1226 P) (ec86419_2359_1_1487 P))

theorem ec86419_2359_1_1495 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6837164) ec86419_2359_1_754 (ec86419_2359_1_1390 P) ec86419_2359_1_238 (ec86419_2359_1_1195 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_1406 P ec86419_2359_1_238 (ec86419_2359_1_135 P) (ec86419_2359_1_1195 P) (ec86419_2359_1_1488 P)

theorem ec86419_2359_1_1496 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6837164) ec86419_2359_1_754 (ec86419_2359_1_1390 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec86419_2359_1_135 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec86419_2359_1_754 ec86419_2359_1_238) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_1405 P ec86419_2359_1_238 (ec86419_2359_1_135 P) (ec86419_2359_1_1195 P) (ec86419_2359_1_1488 P)

theorem ec86419_2359_1_1497 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6837164) ec86419_2359_1_754 (ec86419_2359_1_1390 P)) (ec86419_2359_1_135 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec86419_2359_1_754 ec86419_2359_1_238) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_1407 P ec86419_2359_1_238 (ec86419_2359_1_135 P) (ec86419_2359_1_1195 P) (ec86419_2359_1_1488 P)

theorem ec86419_2359_1_1498 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1283 P) (Nat.add ec86419_2359_1_795 ec86419_2359_1_1053) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_1286 P ec86419_2359_1_795 ec86419_2359_1_1053 Bool.true Bool.true (ec86419_2359_1_1288 P ec86419_2359_1_602 ec86419_2359_1_213 ec86419_2359_1_563 ec86419_2359_1_532 (ec86419_2359_1_1290 P ec86419_2359_1_577 ec86419_2359_1_539 (nat_lit 100) (ec86419_2359_1_1282 P ec86419_2359_1_20 ec86419_2359_1_577 ec86419_2359_1_368 (ec86419_2359_1_1441 P))) (ec86419_2359_1_1289 P ec86419_2359_1_114 ec86419_2359_1_501 (nat_lit 70) (ec86419_2359_1_1447 P)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.2) (ec86419_2359_1_1286 P ec86419_2359_1_572 ec86419_2359_1_870 Bool.true Bool.false (ec86419_2359_1_1287 P ec86419_2359_1_524 Bool.true (nat_lit 117597993469898391551929) (ec86419_2359_1_1288 P OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec86419_2359_1_114 (nat_lit 0) ec86419_2359_1_501 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec86419_2359_1_1283 P)) (ec86419_2359_1_1447 P) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (ec86419_2359_1_1287 P ec86419_2359_1_830 Bool.false (nat_lit 24) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec86419_2359_1_1283 P) (ec86419_2359_1_646 P) (ec86419_2359_1_609 P) ec86419_2359_1_556 ec86419_2359_1_585 (ec86419_2359_1_1282 P ec86419_2359_1_102 (ec86419_2359_1_646 P) ec86419_2359_1_788 (ec86419_2359_1_1432 P)) (ec86419_2359_1_1281 P ec86419_2359_1_142 (ec86419_2359_1_609 P) (ec86419_2359_1_1071 P) (ec86419_2359_1_1427 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec86419_2359_1_590 P)).2)))

theorem ec86419_2359_1_1501 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1283 P) ec86419_2359_1_1248 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1283 P) (Nat.add ec86419_2359_1_1205 ec86419_2359_1_1248) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_1286 P ec86419_2359_1_1205 ec86419_2359_1_1248 Bool.true Bool.true (ec86419_2359_1_1498 P)

theorem ec86419_2359_1_1502 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6837164) ec86419_2359_1_754 (ec86419_2359_1_1390 P)) (ec86419_2359_1_595 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec86419_2359_1_754 ec86419_2359_1_163) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_1407 P ec86419_2359_1_163 (ec86419_2359_1_595 P) (ec86419_2359_1_1073 P) (ec86419_2359_1_1495 P)

theorem ec86419_2359_1_1503 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6837164) ec86419_2359_1_754 (ec86419_2359_1_1390 P) ec86419_2359_1_163 (ec86419_2359_1_1073 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_1406 P ec86419_2359_1_163 (ec86419_2359_1_595 P) (ec86419_2359_1_1073 P) (ec86419_2359_1_1495 P)

theorem ec86419_2359_1_1504 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6837164) ec86419_2359_1_754 (ec86419_2359_1_1390 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec86419_2359_1_595 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec86419_2359_1_754 ec86419_2359_1_163) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_1405 P ec86419_2359_1_163 (ec86419_2359_1_595 P) (ec86419_2359_1_1073 P) (ec86419_2359_1_1495 P)

theorem ec86419_2359_1_1505 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec86419_2359_1_1403 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec86419_2359_1_60) ec86419_2359_1_1012 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec86419_2359_1_1403 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec86419_2359_1_135 P) ec86419_2359_1_60)) (Nat.add ec86419_2359_1_849 ec86419_2359_1_1012) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_1410 P (ec86419_2359_1_135 P) ec86419_2359_1_60 ec86419_2359_1_849 ec86419_2359_1_1012 (ec86419_2359_1_1496 P)

theorem ec86419_2359_1_1513 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6837164) ec86419_2359_1_754 (ec86419_2359_1_1390 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec86419_2359_1_577) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec86419_2359_1_754 ec86419_2359_1_74) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_1405 P ec86419_2359_1_74 ec86419_2359_1_577 (ec86419_2359_1_833 P) (ec86419_2359_1_1503 P)

theorem ec86419_2359_1_1514 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6837164) ec86419_2359_1_754 (ec86419_2359_1_1390 P)) ec86419_2359_1_577 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec86419_2359_1_754 ec86419_2359_1_74) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_1407 P ec86419_2359_1_74 ec86419_2359_1_577 (ec86419_2359_1_833 P) (ec86419_2359_1_1503 P)

theorem ec86419_2359_1_1515 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6837164) ec86419_2359_1_754 (ec86419_2359_1_1390 P) ec86419_2359_1_74 (ec86419_2359_1_833 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_1406 P ec86419_2359_1_74 ec86419_2359_1_577 (ec86419_2359_1_833 P) (ec86419_2359_1_1503 P)

theorem ec86419_2359_1_1518 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec86419_2359_1_1403 P) (ec86419_2359_1_174 P) ec86419_2359_1_986 → @Eq.{1} Real (ec86419_2359_1_595 P) (ec86419_2359_1_174 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1403 P) (Nat.add ec86419_2359_1_842 ec86419_2359_1_986) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_1413 P (ec86419_2359_1_595 P) (ec86419_2359_1_174 P) ec86419_2359_1_842 ec86419_2359_1_986 (ec86419_2359_1_1504 P)

theorem ec86419_2359_1_1522 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6837164) ec86419_2359_1_754 (ec86419_2359_1_1390 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec86419_2359_1_669 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec86419_2359_1_754 ec86419_2359_1_4) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_1405 P ec86419_2359_1_4 (ec86419_2359_1_669 P) ec86419_2359_1_357 (ec86419_2359_1_1515 P)

theorem ec86419_2359_1_1523 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6837164) ec86419_2359_1_754 (ec86419_2359_1_1390 P) ec86419_2359_1_4 ec86419_2359_1_357 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_1406 P ec86419_2359_1_4 (ec86419_2359_1_669 P) ec86419_2359_1_357 (ec86419_2359_1_1515 P)

theorem ec86419_2359_1_1524 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6837164) ec86419_2359_1_754 (ec86419_2359_1_1390 P)) (ec86419_2359_1_669 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec86419_2359_1_754 ec86419_2359_1_4) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_1407 P ec86419_2359_1_4 (ec86419_2359_1_669 P) ec86419_2359_1_357 (ec86419_2359_1_1515 P)

theorem ec86419_2359_1_1526 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec86419_2359_1_1403 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec86419_2359_1_577) (Nat.mul (nat_lit 100) ec86419_2359_1_806) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_1422 P (nat_lit 100) (ec86419_2359_1_1514 P)

theorem ec86419_2359_1_1527 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec86419_2359_1_1403 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 8) ec86419_2359_1_577) (Nat.mul (nat_lit 8) ec86419_2359_1_806) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_1422 P (nat_lit 8) (ec86419_2359_1_1514 P)

theorem ec86419_2359_1_1528 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec86419_2359_1_1403 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec86419_2359_1_577)) (Nat.mul (nat_lit 594) ec86419_2359_1_812) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_1414 P ec86419_2359_1_577 ec86419_2359_1_812 (nat_lit 594) (ec86419_2359_1_1513 P)

theorem ec86419_2359_1_1529 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec86419_2359_1_1403 P) ec86419_2359_1_53 ec86419_2359_1_1037 → @Eq.{1} Real ec86419_2359_1_53 ec86419_2359_1_577 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1403 P) (Nat.add ec86419_2359_1_812 ec86419_2359_1_1037) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_1415 P ec86419_2359_1_577 ec86419_2359_1_53 ec86419_2359_1_812 ec86419_2359_1_1037 (ec86419_2359_1_1513 P)

theorem ec86419_2359_1_1536 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6837164) ec86419_2359_1_754 (ec86419_2359_1_1390 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec86419_2359_1_114) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec86419_2359_1_754 (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_1405 P (nat_lit 1) ec86419_2359_1_114 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 6837164)) (ec86419_2359_1_1523 P)

theorem ec86419_2359_1_1537 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6837164) ec86419_2359_1_754 (ec86419_2359_1_1390 P)) ec86419_2359_1_114 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec86419_2359_1_754 (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_1407 P (nat_lit 1) ec86419_2359_1_114 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 6837164)) (ec86419_2359_1_1523 P)

theorem ec86419_2359_1_1541 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec86419_2359_1_1403 P) (ec86419_2359_1_595 P) ec86419_2359_1_839 → @Eq.{1} Real (ec86419_2359_1_669 P) (ec86419_2359_1_595 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1403 P) (Nat.add ec86419_2359_1_796 ec86419_2359_1_839) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_1413 P (ec86419_2359_1_669 P) (ec86419_2359_1_595 P) ec86419_2359_1_796 ec86419_2359_1_839 (ec86419_2359_1_1522 P)

theorem ec86419_2359_1_1542 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec86419_2359_1_1403 P) ec86419_2359_1_612 ec86419_2359_1_838 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec86419_2359_1_1403 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec86419_2359_1_669 P) ec86419_2359_1_612) (Nat.add ec86419_2359_1_789 ec86419_2359_1_838) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec86419_2359_1_1403 P) (ec86419_2359_1_669 P) ec86419_2359_1_612 ec86419_2359_1_789 ec86419_2359_1_838 (ec86419_2359_1_1524 P)

theorem ec86419_2359_1_1543 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec86419_2359_1_1403 P) ec86419_2359_1_105 ec86419_2359_1_1069 → @LE.le.{0} Real Real.instLE ec86419_2359_1_608 ec86419_2359_1_105 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1403 P) (Nat.add ec86419_2359_1_836 ec86419_2359_1_1069) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_1416 P ec86419_2359_1_608 ec86419_2359_1_105 ec86419_2359_1_836 ec86419_2359_1_1069 (ec86419_2359_1_1528 P)

theorem ec86419_2359_1_1548 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real ec86419_2359_1_58 ec86419_2359_1_360 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1403 P) (Nat.add ec86419_2359_1_1232 ec86419_2359_1_978) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_1415 P ec86419_2359_1_360 ec86419_2359_1_58 ec86419_2359_1_1232 ec86419_2359_1_978 (ec86419_2359_1_1410 P ec86419_2359_1_110 ec86419_2359_1_54 ec86419_2359_1_1048 ec86419_2359_1_1045 (ec86419_2359_1_1414 P ec86419_2359_1_53 ec86419_2359_1_1038 (nat_lit 6) (ec86419_2359_1_1405 P ec86419_2359_1_687 ec86419_2359_1_53 (ec86419_2359_1_1361 P) (ec86419_2359_1_1455 P))) (ec86419_2359_1_1405 P ec86419_2359_1_716 ec86419_2359_1_54 (ec86419_2359_1_1380 P) (ec86419_2359_1_1444 P))) (ec86419_2359_1_1407 P ec86419_2359_1_617 ec86419_2359_1_58 (ec86419_2359_1_1346 P) (ec86419_2359_1_1465 P))

theorem ec86419_2359_1_1549 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1403 P) (Nat.add ec86419_2359_1_1232 ec86419_2359_1_978) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_1548 P ec86419_2359_1_416

theorem ec86419_2359_1_1552 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec86419_2359_1_1403 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec86419_2359_1_114)) (Nat.mul (nat_lit 69) ec86419_2359_1_776) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_1414 P ec86419_2359_1_114 ec86419_2359_1_776 (nat_lit 69) (ec86419_2359_1_1536 P)

theorem ec86419_2359_1_1556 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec86419_2359_1_114 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1403 P) (Nat.add (nat_lit 0) ec86419_2359_1_767) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_1412 P OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec86419_2359_1_114 (nat_lit 0) ec86419_2359_1_767 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec86419_2359_1_1403 P)) (ec86419_2359_1_1537 P)

theorem ec86419_2359_1_1557 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1403 P) (Nat.add (nat_lit 0) ec86419_2359_1_767) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_1556 P OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule

theorem ec86419_2359_1_1559 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1403 P) (Nat.mul (Nat.succ (nat_lit 31999)) ec86419_2359_1_1278) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_1409 P ec86419_2359_1_1278 Bool.false (nat_lit 31999) (ec86419_2359_1_1549 P)

theorem ec86419_2359_1_1561 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec86419_2359_1_1403 P) ec86419_2359_1_602 ec86419_2359_1_828 → @LT.lt.{0} Real Real.instLT ec86419_2359_1_194 ec86419_2359_1_602 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1403 P) (Nat.add ec86419_2359_1_794 ec86419_2359_1_828) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_1412 P ec86419_2359_1_194 ec86419_2359_1_602 ec86419_2359_1_794 ec86419_2359_1_828 (ec86419_2359_1_1552 P)

theorem ec86419_2359_1_1563 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (ec86419_2359_1_596 P) (ec86419_2359_1_138 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1403 P) (Nat.add ec86419_2359_1_993 ec86419_2359_1_952) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_1415 P (ec86419_2359_1_138 P) (ec86419_2359_1_596 P) ec86419_2359_1_993 ec86419_2359_1_952 (ec86419_2359_1_1414 P (ec86419_2359_1_86 P) ec86419_2359_1_960 (nat_lit 300) (ec86419_2359_1_1405 P ec86419_2359_1_579 (ec86419_2359_1_86 P) (ec86419_2359_1_1341 P) (ec86419_2359_1_1470 P))) (ec86419_2359_1_1407 P ec86419_2359_1_561 (ec86419_2359_1_596 P) (ec86419_2359_1_1327 P) (ec86419_2359_1_1475 P))

theorem ec86419_2359_1_1564 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1403 P) (Nat.add ec86419_2359_1_993 ec86419_2359_1_952) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_1563 P (ec86419_2359_1_487 P)

theorem ec86419_2359_1_1566 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1403 P) (Nat.mul (Nat.succ (nat_lit 437390)) ec86419_2359_1_791) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_1409 P ec86419_2359_1_791 Bool.true (nat_lit 437390) (ec86419_2359_1_1557 P)

theorem ec86419_2359_1_1567 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1403 P) ec86419_2359_1_1230 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1403 P) (Nat.add ec86419_2359_1_1280 ec86419_2359_1_1230) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_1411 P ec86419_2359_1_1280 ec86419_2359_1_1230 Bool.false Bool.false (ec86419_2359_1_1559 P)

theorem ec86419_2359_1_1569 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1403 P) (Nat.mul (Nat.succ (nat_lit 399)) ec86419_2359_1_1222) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_1409 P ec86419_2359_1_1222 Bool.false (nat_lit 399) (ec86419_2359_1_1564 P)

theorem ec86419_2359_1_1573 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real ec86419_2359_1_692 ec86419_2359_1_58 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1403 P) (Nat.add ec86419_2359_1_982 ec86419_2359_1_910) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_1415 P ec86419_2359_1_58 ec86419_2359_1_692 ec86419_2359_1_982 ec86419_2359_1_910 (ec86419_2359_1_1405 P ec86419_2359_1_617 ec86419_2359_1_58 (ec86419_2359_1_1346 P) (ec86419_2359_1_1465 P)) (ec86419_2359_1_1407 P ec86419_2359_1_473 ec86419_2359_1_692 (ec86419_2359_1_1238 P) (ec86419_2359_1_1486 P))

theorem ec86419_2359_1_1574 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE ec86419_2359_1_608 ec86419_2359_1_105 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1403 P) (Nat.add ec86419_2359_1_836 ec86419_2359_1_1069) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_1543 P (ec86419_2359_1_1408 P ec86419_2359_1_52 ec86419_2359_1_1056 (nat_lit 256) (ec86419_2359_1_1407 P ec86419_2359_1_744 ec86419_2359_1_52 (ec86419_2359_1_1384 P) (ec86419_2359_1_1404 P)))

theorem ec86419_2359_1_1575 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1403 P) (Nat.add ec86419_2359_1_836 ec86419_2359_1_1069) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_1574 P ec86419_2359_1_423

theorem ec86419_2359_1_1577 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1403 P) (Nat.add ec86419_2359_1_982 ec86419_2359_1_910) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_1573 P ec86419_2359_1_951

theorem ec86419_2359_1_1578 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE (ec86419_2359_1_167 P) (ec86419_2359_1_86 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1403 P) (Nat.add ec86419_2359_1_921 ec86419_2359_1_961) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_1416 P (ec86419_2359_1_167 P) (ec86419_2359_1_86 P) ec86419_2359_1_921 ec86419_2359_1_961 (ec86419_2359_1_1405 P ec86419_2359_1_515 (ec86419_2359_1_167 P) (ec86419_2359_1_1271 P) (ec86419_2359_1_1485 P)) (ec86419_2359_1_1474 P)

theorem ec86419_2359_1_1579 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec86419_2359_1_1403 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec86419_2359_1_135 P) ec86419_2359_1_60)) (Nat.add ec86419_2359_1_849 ec86419_2359_1_1012) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_1505 P (ec86419_2359_1_1405 P ec86419_2359_1_654 ec86419_2359_1_60 (ec86419_2359_1_1355 P) (ec86419_2359_1_1460 P))

theorem ec86419_2359_1_1581 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1403 P) (Nat.mul (Nat.succ (nat_lit 749)) ec86419_2359_1_1220) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_1409 P ec86419_2359_1_1220 Bool.false (nat_lit 749) (ec86419_2359_1_1575 P)

theorem ec86419_2359_1_1582 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1403 P) (Nat.mul (Nat.succ (nat_lit 31999)) ec86419_2359_1_1211) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_1409 P ec86419_2359_1_1211 Bool.false (nat_lit 31999) (ec86419_2359_1_1577 P)

theorem ec86419_2359_1_1583 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real ec86419_2359_1_53 ec86419_2359_1_577 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1403 P) (Nat.add ec86419_2359_1_812 ec86419_2359_1_1037) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_1529 P (ec86419_2359_1_1461 P)

theorem ec86419_2359_1_1584 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1403 P) (Nat.add ec86419_2359_1_812 ec86419_2359_1_1037) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_1583 P (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.false)

theorem ec86419_2359_1_1587 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec86419_2359_1_1403 P) (ec86419_2359_1_640 P) ec86419_2359_1_937 → @Eq.{1} Real (ec86419_2359_1_640 P) (ec86419_2359_1_419 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1403 P) (Nat.add ec86419_2359_1_1207 ec86419_2359_1_937) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_1415 P (ec86419_2359_1_419 P) (ec86419_2359_1_640 P) ec86419_2359_1_1207 ec86419_2359_1_937 (ec86419_2359_1_1579 P)

theorem ec86419_2359_1_1588 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1403 P) ec86419_2359_1_823 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1403 P) (Nat.add ec86419_2359_1_1223 ec86419_2359_1_823) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_1411 P ec86419_2359_1_1223 ec86419_2359_1_823 Bool.false Bool.true (ec86419_2359_1_1581 P)

theorem ec86419_2359_1_1589 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1403 P) (Nat.mul (Nat.succ (nat_lit 191599)) ec86419_2359_1_1199) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_1409 P ec86419_2359_1_1199 Bool.false (nat_lit 191599) (ec86419_2359_1_1584 P)

theorem ec86419_2359_1_1593 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1403 P) ec86419_2359_1_1237 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1403 P) (Nat.add ec86419_2359_1_1208 ec86419_2359_1_1237) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_1411 P ec86419_2359_1_1208 ec86419_2359_1_1237 Bool.false Bool.false (ec86419_2359_1_1589 P)

theorem ec86419_2359_1_1599 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE (ec86419_2359_1_596 P) (ec86419_2359_1_59 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1403 P) (Nat.add ec86419_2359_1_949 ec86419_2359_1_886) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_1416 P (ec86419_2359_1_596 P) (ec86419_2359_1_59 P) ec86419_2359_1_949 ec86419_2359_1_886 (ec86419_2359_1_1405 P ec86419_2359_1_561 (ec86419_2359_1_596 P) (ec86419_2359_1_1327 P) (ec86419_2359_1_1475 P)) (ec86419_2359_1_1407 P ec86419_2359_1_391 (ec86419_2359_1_59 P) (ec86419_2359_1_1226 P) (ec86419_2359_1_1487 P))

theorem ec86419_2359_1_1605 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE ec86419_2359_1_692 (ec86419_2359_1_167 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1403 P) (Nat.add ec86419_2359_1_909 ec86419_2359_1_924) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_1416 P ec86419_2359_1_692 (ec86419_2359_1_167 P) ec86419_2359_1_909 ec86419_2359_1_924 (ec86419_2359_1_1405 P ec86419_2359_1_473 ec86419_2359_1_692 (ec86419_2359_1_1238 P) (ec86419_2359_1_1486 P)) (ec86419_2359_1_1407 P ec86419_2359_1_515 (ec86419_2359_1_167 P) (ec86419_2359_1_1271 P) (ec86419_2359_1_1485 P))

theorem ec86419_2359_1_1607 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (ec86419_2359_1_595 P) (ec86419_2359_1_174 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1403 P) (Nat.add ec86419_2359_1_842 ec86419_2359_1_986) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_1518 P (ec86419_2359_1_1408 P (ec86419_2359_1_86 P) ec86419_2359_1_961 (nat_lit 220) (ec86419_2359_1_1474 P))

theorem ec86419_2359_1_1608 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1403 P) (Nat.add ec86419_2359_1_842 ec86419_2359_1_986) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_1607 P (ec86419_2359_1_488 P)

theorem ec86419_2359_1_1614 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1403 P) (Nat.mul (Nat.succ (nat_lit 399)) ec86419_2359_1_1194) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_1409 P ec86419_2359_1_1194 Bool.false (nat_lit 399) (ec86419_2359_1_1608 P)

theorem ec86419_2359_1_1624 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1403 P) ec86419_2359_1_1216 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1403 P) (Nat.add ec86419_2359_1_1203 ec86419_2359_1_1216) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_1411 P ec86419_2359_1_1203 ec86419_2359_1_1216 Bool.false Bool.false (ec86419_2359_1_1614 P)

theorem ec86419_2359_1_1630 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (ec86419_2359_1_135 P) (ec86419_2359_1_59 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1403 P) (Nat.add ec86419_2359_1_883 ec86419_2359_1_857) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_1493 P (ec86419_2359_1_1497 P)

theorem ec86419_2359_1_1631 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1403 P) (Nat.add ec86419_2359_1_883 ec86419_2359_1_857) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_1630 P (ec86419_2359_1_55 P)

theorem ec86419_2359_1_1637 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1403 P) (Nat.mul (Nat.succ (nat_lit 399)) ec86419_2359_1_1168) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_1409 P ec86419_2359_1_1168 Bool.false (nat_lit 399) (ec86419_2359_1_1631 P)

theorem ec86419_2359_1_1652 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1403 P) (Nat.add ec86419_2359_1_1208 ec86419_2359_1_1237) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_1593 P (ec86419_2359_1_1409 P ec86419_2359_1_1236 Bool.false (nat_lit 31999) (ec86419_2359_1_1415 P ec86419_2359_1_121 ec86419_2359_1_54 ec86419_2359_1_1064 ec86419_2359_1_1043 (ec86419_2359_1_1414 P ec86419_2359_1_52 ec86419_2359_1_1054 (nat_lit 6) (ec86419_2359_1_1405 P ec86419_2359_1_744 ec86419_2359_1_52 (ec86419_2359_1_1384 P) (ec86419_2359_1_1404 P))) (ec86419_2359_1_1407 P ec86419_2359_1_716 ec86419_2359_1_54 (ec86419_2359_1_1380 P) (ec86419_2359_1_1444 P)) ec86419_2359_1_195))

theorem ec86419_2359_1_1653 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (ec86419_2359_1_640 P) (ec86419_2359_1_419 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1403 P) (Nat.add ec86419_2359_1_1207 ec86419_2359_1_937) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_1587 P (ec86419_2359_1_1407 P ec86419_2359_1_527 (ec86419_2359_1_640 P) (ec86419_2359_1_1296 P) (ec86419_2359_1_1479 P))

theorem ec86419_2359_1_1655 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (ec86419_2359_1_669 P) (ec86419_2359_1_595 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1403 P) (Nat.add ec86419_2359_1_796 ec86419_2359_1_839) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_1541 P (ec86419_2359_1_1502 P)

theorem ec86419_2359_1_1656 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1403 P) (Nat.add ec86419_2359_1_796 ec86419_2359_1_839) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_1655 P (ec86419_2359_1_592 P)

theorem ec86419_2359_1_1660 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1403 P) (Nat.add ec86419_2359_1_1280 ec86419_2359_1_1230) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_1567 P (ec86419_2359_1_1409 P ec86419_2359_1_1228 Bool.false (nat_lit 399) (ec86419_2359_1_1415 P ec86419_2359_1_71 ec86419_2359_1_60 ec86419_2359_1_1037 ec86419_2359_1_1018 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec86419_2359_1_1403 P) ec86419_2359_1_53 ec86419_2359_1_1037 (ec86419_2359_1_1461 P)) (ec86419_2359_1_1407 P ec86419_2359_1_654 ec86419_2359_1_60 (ec86419_2359_1_1355 P) (ec86419_2359_1_1460 P)) ec86419_2359_1_38))

theorem ec86419_2359_1_1661 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1403 P) (Nat.mul (Nat.succ (nat_lit 399)) ec86419_2359_1_1119) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_1409 P ec86419_2359_1_1119 Bool.false (nat_lit 399) (ec86419_2359_1_1656 P)

theorem ec86419_2359_1_1669 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec86419_2359_1_1403 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec86419_2359_1_669 P) ec86419_2359_1_612) (Nat.add ec86419_2359_1_789 ec86419_2359_1_838) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_1542 P (ec86419_2359_1_1527 P)

theorem ec86419_2359_1_1673 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1403 P) ec86419_2359_1_1173 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1403 P) (Nat.add ec86419_2359_1_1153 ec86419_2359_1_1173) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_1411 P ec86419_2359_1_1153 ec86419_2359_1_1173 Bool.false Bool.false (ec86419_2359_1_1661 P)

theorem ec86419_2359_1_1674 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1403 P) ec86419_2359_1_1323 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1403 P) (Nat.add ec86419_2359_1_1345 ec86419_2359_1_1323) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_1411 P ec86419_2359_1_1345 ec86419_2359_1_1323 Bool.false Bool.false (ec86419_2359_1_1660 P)

theorem ec86419_2359_1_1677 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT ec86419_2359_1_194 ec86419_2359_1_602 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1403 P) (Nat.add ec86419_2359_1_794 ec86419_2359_1_828) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_1561 P (ec86419_2359_1_1526 P)

theorem ec86419_2359_1_1678 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1403 P) (Nat.add ec86419_2359_1_794 ec86419_2359_1_828) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_1677 P OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.1

theorem ec86419_2359_1_1683 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1403 P) (Nat.mul (Nat.succ (nat_lit 6338)) ec86419_2359_1_1121) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_1409 P ec86419_2359_1_1121 Bool.true (nat_lit 6338) (ec86419_2359_1_1678 P)

theorem ec86419_2359_1_1687 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1403 P) ec86419_2359_1_1224 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1403 P) (Nat.add ec86419_2359_1_1154 ec86419_2359_1_1224) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_1411 P ec86419_2359_1_1154 ec86419_2359_1_1224 Bool.true Bool.false (ec86419_2359_1_1683 P)

theorem ec86419_2359_1_1688 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6837164) ec86419_2359_1_754 (ec86419_2359_1_1390 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec86419_2359_1_640 P)) (ec86419_2359_1_764 ec86419_2359_1_527) → ∀ (n : Nat), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 6837164) ec86419_2359_1_754 (Nat.add (Nat.add ec86419_2359_1_1426 ec86419_2359_1_1430) (Nat.mul (Nat.succ n) (Nat.add (ec86419_2359_1_764 ec86419_2359_1_527) (Nat.add ec86419_2359_1_789 ec86419_2359_1_838))))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6837164) ec86419_2359_1_754 (ec86419_2359_1_1390 P)) (Nat.add ec86419_2359_1_1426 ec86419_2359_1_1430) Bool.true → @LT.lt.{0} Real Real.instLT (ec86419_2359_1_926 P) (ec86419_2359_1_640 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 6837164) ec86419_2359_1_754 (ec86419_2359_1_1390 P) (Nat.add ec86419_2359_1_1426 ec86419_2359_1_1430) (ec86419_2359_1_926 P) (ec86419_2359_1_640 P) (Nat.add ec86419_2359_1_789 ec86419_2359_1_838) (ec86419_2359_1_764 ec86419_2359_1_527) (ec86419_2359_1_1669 P)

theorem ec86419_2359_1_1710 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1403 P) (Nat.add ec86419_2359_1_1223 ec86419_2359_1_823) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_1588 P (ec86419_2359_1_1566 P)

theorem ec86419_2359_1_1721 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1403 P) ec86419_2359_1_1294 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1403 P) (Nat.add ec86419_2359_1_1251 ec86419_2359_1_1294) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_1411 P ec86419_2359_1_1251 ec86419_2359_1_1294 Bool.true Bool.true (ec86419_2359_1_1710 P)

theorem ec86419_2359_1_1730 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (n : Nat), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 6837164) ec86419_2359_1_754 (Nat.add (Nat.add ec86419_2359_1_1426 ec86419_2359_1_1430) (Nat.mul (Nat.succ n) (Nat.add (ec86419_2359_1_764 ec86419_2359_1_527) (Nat.add ec86419_2359_1_789 ec86419_2359_1_838))))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6837164) ec86419_2359_1_754 (ec86419_2359_1_1390 P)) (Nat.add ec86419_2359_1_1426 ec86419_2359_1_1430) Bool.true → @LT.lt.{0} Real Real.instLT (ec86419_2359_1_926 P) (ec86419_2359_1_640 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_1688 P (ec86419_2359_1_1405 P ec86419_2359_1_527 (ec86419_2359_1_640 P) (ec86419_2359_1_1296 P) (ec86419_2359_1_1479 P))

theorem ec86419_2359_1_1731 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 6837164) ec86419_2359_1_754 (Nat.add (Nat.add ec86419_2359_1_1426 ec86419_2359_1_1430) (Nat.mul (Nat.succ (nat_lit 399)) (Nat.add (ec86419_2359_1_764 ec86419_2359_1_527) (Nat.add ec86419_2359_1_789 ec86419_2359_1_838))))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6837164) ec86419_2359_1_754 (ec86419_2359_1_1390 P)) (Nat.add ec86419_2359_1_1426 ec86419_2359_1_1430) Bool.true → @LT.lt.{0} Real Real.instLT (ec86419_2359_1_926 P) (ec86419_2359_1_640 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_1730 P (nat_lit 399)

theorem ec86419_2359_1_1732 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6837164) ec86419_2359_1_754 (ec86419_2359_1_1390 P)) (Nat.add ec86419_2359_1_1426 ec86419_2359_1_1430) Bool.true → @LT.lt.{0} Real Real.instLT (ec86419_2359_1_926 P) (ec86419_2359_1_640 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_1731 P (@Eq.refl.{1} Bool Bool.true)

theorem ec86419_2359_1_1733 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1403 P) (Nat.add ec86419_2359_1_1203 ec86419_2359_1_1216) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_1624 P (ec86419_2359_1_1582 P)

theorem ec86419_2359_1_1742 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1403 P) (Nat.add ec86419_2359_1_1154 ec86419_2359_1_1224) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_1687 P (ec86419_2359_1_1569 P)

theorem ec86419_2359_1_1747 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1403 P) (Nat.add ec86419_2359_1_1153 ec86419_2359_1_1173) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_1673 P (ec86419_2359_1_1637 P)

theorem ec86419_2359_1_1749 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1403 P) ec86419_2359_1_1301 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1403 P) (Nat.add ec86419_2359_1_1270 ec86419_2359_1_1301) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_1411 P ec86419_2359_1_1270 ec86419_2359_1_1301 Bool.false Bool.false (ec86419_2359_1_1747 P)

theorem ec86419_2359_1_1751 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1403 P) (Nat.add ec86419_2359_1_1345 ec86419_2359_1_1323) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_1674 P (ec86419_2359_1_1652 P)

theorem ec86419_2359_1_1757 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1403 P) ec86419_2359_1_1388 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1403 P) (Nat.add ec86419_2359_1_1421 ec86419_2359_1_1388) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_1411 P ec86419_2359_1_1421 ec86419_2359_1_1388 Bool.false Bool.false (ec86419_2359_1_1751 P)

theorem ec86419_2359_1_1770 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1403 P) (Nat.add ec86419_2359_1_1251 ec86419_2359_1_1294) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_1721 P (ec86419_2359_1_1742 P)

theorem ec86419_2359_1_1771 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1403 P) ec86419_2359_1_1363 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1403 P) (Nat.add ec86419_2359_1_1358 ec86419_2359_1_1363) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_1411 P ec86419_2359_1_1358 ec86419_2359_1_1363 Bool.true Bool.false (ec86419_2359_1_1770 P)

theorem ec86419_2359_1_1774 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1403 P) (Nat.add ec86419_2359_1_1270 ec86419_2359_1_1301) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_1749 P (ec86419_2359_1_1733 P)

theorem ec86419_2359_1_1778 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1403 P) (Nat.add ec86419_2359_1_1358 ec86419_2359_1_1363) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_1771 P (ec86419_2359_1_1774 P)

theorem ec86419_2359_1_1779 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1403 P) ec86419_2359_1_1430 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1403 P) (Nat.add ec86419_2359_1_1426 ec86419_2359_1_1430) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_1411 P ec86419_2359_1_1426 ec86419_2359_1_1430 Bool.true Bool.false (ec86419_2359_1_1778 P)

theorem ec86419_2359_1_1806 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (v : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1881567895518374264937200) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1881567895518374264937200) ec86419_2359_1_493 (ec86419_2359_1_1291 P v) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1881567895518374264937200) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1881567895518374264937200) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1881567895518374264937200) ec86419_2359_1_493 (ec86419_2359_1_1291 P v)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec86419_2359_1_493 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (v : Real) ↦ ec86419_2359_1_1307 P v

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_NetworkExistence
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatMstar _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatN _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatN_1 _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Existence of simultaneous transports at the simulation primes

Ordinary box expansion gives a common transport from the initial box
to an intermediate box. From there, expand to the scale of the padding
list, realize the central translation, and return along the translated
expansion. At each helper the second transport agrees with the target
modulo a prime power. Both transports use integer matrices.
-/

noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport

open OAI.NumberTheory.ABC Decoder Transport Real Filter

attribute [local instance] s_ne_zero

/-! ## Three scales besides those internal to `CentralTransport` -/

variable (P : ProbeParameters)

@[reducible] noncomputable def ec53021_2566_1_68 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_2566_1_67

@[reducible] noncomputable def ec53021_2566_1_69 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_2566_1_67

@[reducible] noncomputable def ec53021_2566_1_76 :
    Nat :=
  ec53021_2566_1_68 ec53021_2566_1_15

@[reducible] noncomputable def ec53021_2566_1_97 :
    Nat :=
  ec53021_2566_1_69 ec53021_2566_1_50

variable {P} (r : Plan P)

namespace Plan

theorem ec53021_2689_1_6 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), And (@LE.le.{0} Real Real.instLE (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (OAI.NumberTheory.ABC.Scale.S (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P)) (@OfNat.ofNat.{0} Nat (nat_lit 300) (instOfNatNat (nat_lit 300)))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (@LE.le.{0} Real Real.instLE (Real.exp (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@OfNat.ofNat.{0} Real (nat_lit 10000) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10000) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9999) (instOfNatNat (nat_lit 9999))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 9998) (instOfNatNat (nat_lit 9998))))))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.scale_bounds P).2.2

@[reducible] noncomputable def ec53021_2689_1_20 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_2689_1_19

@[reducible] noncomputable def ec53021_2689_1_23 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_2689_1_19

@[reducible] noncomputable def ec53021_2689_1_24 :
    Nat :=
  ec53021_2689_1_20 (nat_lit 1)

@[reducible] noncomputable def ec53021_2689_1_28 :
    Nat :=
  ec53021_2689_1_23 (nat_lit 1)

@[reducible] noncomputable def ec53021_2689_1_30 :
    Nat :=
  Nat.mul (nat_lit 1000000) ec53021_2689_1_24

@[reducible] noncomputable def ec53021_2689_1_31 :
    Nat :=
  ec53021_2689_1_23 ec53021_2689_1_4

@[reducible] noncomputable def ec53021_2689_1_33 :
    Nat :=
  Nat.add (nat_lit 0) ec53021_2689_1_28

@[reducible] noncomputable def ec53021_2689_1_37 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 999999)) ec53021_2689_1_33

@[reducible] noncomputable def ec53021_2689_1_43 :
    Nat :=
  Nat.add ec53021_2689_1_30 ec53021_2689_1_31

theorem ec53021_2689_1_58 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE (@Nat.cast.{0} Real Real.instNatCast ec53021_2689_1_51) (@Nat.cast.{0} Real Real.instNatCast (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLe ec53021_2689_1_51 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.scale_bounds P).1

theorem ec53021_2689_1_63 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (Real.exp (ec53021_2689_1_61 P))) (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec53021_2689_1_61 P))) (ec53021_2689_1_61 P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec53021_2689_1_61 P)

theorem ec53021_2689_1_68 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec53021_2689_1_64 P) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_2689_1_64 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec53021_2689_1_64 P) → @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_2689_1_64 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec53021_2689_1_64 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_2689_1_64 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec53021_2689_1_64 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_2689_1_64 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec53021_2689_1_64 P) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_2689_1_64 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec53021_2689_1_64 P) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_2689_1_64 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec53021_2689_1_64 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_2689_1_64 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec53021_2689_1_64 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_2689_1_64 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec53021_2689_1_64 P) → @LE.le.{0} Real Real.instLE (ec53021_2689_1_64 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_2689_1_64 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_2689_1_64 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_2689_1_64 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_2689_1_64 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53021_2689_1_64 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)))) (@LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_2689_1_64 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_2689_1_64 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53021_2689_1_64 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)))))))))))))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec53021_2689_1_64 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)

@[reducible] noncomputable def ec53021_2689_1_70 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_2689_1_69

@[reducible] noncomputable def ec53021_2689_1_71 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_2689_1_69

@[reducible] noncomputable def ec53021_2689_1_72 :
    Nat :=
  ec53021_2689_1_71 (nat_lit 1)

@[reducible] noncomputable def ec53021_2689_1_73 :
    Nat :=
  ec53021_2689_1_70 (nat_lit 1)

@[reducible] noncomputable def ec53021_2689_1_74 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec53021_2689_1_72

@[reducible] noncomputable def ec53021_2689_1_75 :
    Nat :=
  Nat.mul (nat_lit 69) ec53021_2689_1_73

@[reducible] noncomputable def ec53021_2689_1_77 :
    Nat :=
  ec53021_2689_1_71 ec53021_2689_1_1

@[reducible] noncomputable def ec53021_2689_1_78 :
    Nat :=
  ec53021_2689_1_70 ec53021_2689_1_1

@[reducible] noncomputable def ec53021_2689_1_80 :
    Nat :=
  Nat.add (nat_lit 0) ec53021_2689_1_72

@[reducible] noncomputable def ec53021_2689_1_81 :
    Nat :=
  ec53021_2689_1_71 ec53021_2689_1_15

@[reducible] noncomputable def ec53021_2689_1_82 :
    Nat :=
  ec53021_2689_1_70 ec53021_2689_1_15

@[reducible] noncomputable def ec53021_2689_1_84 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 8076318719930)) ec53021_2689_1_80

@[reducible] noncomputable def ec53021_2689_1_85 :
    Nat :=
  Nat.mul (nat_lit 594) ec53021_2689_1_82

@[reducible] noncomputable def ec53021_2689_1_86 :
    Nat :=
  ec53021_2689_1_71 ec53021_2689_1_25

@[reducible] noncomputable def ec53021_2689_1_87 :
    Nat :=
  Nat.mul (nat_lit 100) ec53021_2689_1_81

@[reducible] noncomputable def ec53021_2689_1_88 :
    Nat :=
  ec53021_2689_1_70 ec53021_2689_1_25

@[reducible] noncomputable def ec53021_2689_1_89 :
    Nat :=
  Nat.mul (nat_lit 256) ec53021_2689_1_86

@[reducible] noncomputable def ec53021_2689_1_90 :
    Nat :=
  ec53021_2689_1_71 ec53021_2689_1_32

@[reducible] noncomputable def ec53021_2689_1_91 :
    Nat :=
  Nat.mul (nat_lit 6) ec53021_2689_1_88

@[reducible] noncomputable def ec53021_2689_1_92 :
    Nat :=
  ec53021_2689_1_70 ec53021_2689_1_32

theorem ec53021_2689_1_93 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec53021_2689_1_19 ec53021_2689_1_76 ec53021_2689_1_19 ec53021_2689_1_76 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 4000004) ec53021_2689_1_19 ec53021_2689_1_76

theorem ec53021_2689_1_96 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec53021_2689_1_19 ec53021_2689_1_76 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000004) ec53021_2689_1_19 ec53021_2689_1_76) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_2689_1_19 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 4000004) ec53021_2689_1_19 ec53021_2689_1_76

theorem ec53021_2689_1_97 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec53021_2689_1_19 ec53021_2689_1_76 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000004) ec53021_2689_1_19 ec53021_2689_1_76) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_2689_1_19 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 4000004) ec53021_2689_1_19 ec53021_2689_1_76

@[reducible] noncomputable def ec53021_2689_1_98 :
    Nat :=
  ec53021_2689_1_71 ec53021_2689_1_34

@[reducible] noncomputable def ec53021_2689_1_99 :
    Nat :=
  ec53021_2689_1_70 ec53021_2689_1_34

@[reducible] noncomputable def ec53021_2689_1_100 :
    Nat :=
  Nat.mul (nat_lit 300) ec53021_2689_1_99

@[reducible] noncomputable def ec53021_2689_1_101 :
    Nat :=
  ec53021_2689_1_71 ec53021_2689_1_38

@[reducible] noncomputable def ec53021_2689_1_102 :
    Nat :=
  ec53021_2689_1_70 ec53021_2689_1_38

@[reducible] noncomputable def ec53021_2689_1_103 :
    Nat :=
  ec53021_2689_1_71 ec53021_2689_1_39

@[reducible] noncomputable def ec53021_2689_1_104 :
    Nat :=
  Nat.mul (nat_lit 65536) ec53021_2689_1_102

@[reducible] noncomputable def ec53021_2689_1_105 :
    Nat :=
  ec53021_2689_1_70 ec53021_2689_1_39

@[reducible] noncomputable def ec53021_2689_1_106 :
    Nat :=
  Nat.mul (nat_lit 300) ec53021_2689_1_105

@[reducible] noncomputable def ec53021_2689_1_107 :
    Nat :=
  ec53021_2689_1_71 ec53021_2689_1_40

@[reducible] noncomputable def ec53021_2689_1_108 :
    Nat :=
  ec53021_2689_1_70 ec53021_2689_1_40

@[reducible] noncomputable def ec53021_2689_1_109 :
    Nat :=
  ec53021_2689_1_71 ec53021_2689_1_42

@[reducible] noncomputable def ec53021_2689_1_110 :
    Nat :=
  ec53021_2689_1_70 ec53021_2689_1_42

@[reducible] noncomputable def ec53021_2689_1_111 :
    Nat :=
  ec53021_2689_1_71 ec53021_2689_1_48

@[reducible] noncomputable def ec53021_2689_1_112 :
    Nat :=
  ec53021_2689_1_70 ec53021_2689_1_48

@[reducible] noncomputable def ec53021_2689_1_113 :
    Nat :=
  ec53021_2689_1_70 ec53021_2689_1_52

@[reducible] noncomputable def ec53021_2689_1_114 :
    Nat :=
  ec53021_2689_1_71 ec53021_2689_1_52

@[reducible] noncomputable def ec53021_2689_1_116 :
    Nat :=
  ec53021_2689_1_71 ec53021_2689_1_54

@[reducible] noncomputable def ec53021_2689_1_117 :
    Nat :=
  ec53021_2689_1_70 ec53021_2689_1_54

@[reducible] noncomputable def ec53021_2689_1_118 :
    Nat :=
  ec53021_2689_1_71 ec53021_2689_1_57

@[reducible] noncomputable def ec53021_2689_1_119 :
    Nat :=
  ec53021_2689_1_70 ec53021_2689_1_57

theorem ec53021_2689_1_120 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (Real.exp (ec53021_2689_1_59 P)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec53021_2689_1_59 P)).1 (ec53021_2689_1_6 P).2

@[reducible] noncomputable def ec53021_2689_1_121 :
    Nat :=
  ec53021_2689_1_71 ec53021_2689_1_60

@[reducible] noncomputable def ec53021_2689_1_123 :
    Nat :=
  ec53021_2689_1_70 ec53021_2689_1_60

@[reducible] noncomputable def ec53021_2689_1_125 :
    Nat :=
  ec53021_2689_1_70 ec53021_2689_1_62

@[reducible] noncomputable def ec53021_2689_1_126 :
    Nat :=
  ec53021_2689_1_71 ec53021_2689_1_62

@[reducible] noncomputable def ec53021_2689_1_127 :
    Nat :=
  ec53021_2689_1_71 ec53021_2689_1_65

@[reducible] noncomputable def ec53021_2689_1_128 :
    Nat :=
  ec53021_2689_1_70 ec53021_2689_1_65

@[reducible] noncomputable def ec53021_2689_1_129 :
    Nat :=
  ec53021_2689_1_71 ec53021_2689_1_67

@[reducible] noncomputable def ec53021_2689_1_130 :
    Nat :=
  ec53021_2689_1_70 ec53021_2689_1_67

@[reducible] noncomputable def ec53021_2689_1_131 :
    Nat :=
  Nat.mul (nat_lit 6) ec53021_2689_1_130

@[reducible] noncomputable def ec53021_2689_1_132 :
    Nat :=
  Nat.add ec53021_2689_1_75 ec53021_2689_1_87

@[reducible] noncomputable def ec53021_2689_1_133 :
    Nat :=
  Nat.add ec53021_2689_1_90 ec53021_2689_1_74

@[reducible] noncomputable def ec53021_2689_1_134 :
    Nat :=
  Nat.add ec53021_2689_1_91 ec53021_2689_1_77

@[reducible] noncomputable def ec53021_2689_1_135 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 117503999998)) ec53021_2689_1_132

@[reducible] noncomputable def ec53021_2689_1_136 :
    Nat :=
  ec53021_2689_1_7 ec53021_2689_1_134

@[reducible] noncomputable def ec53021_2689_1_138 :
    Nat :=
  Nat.add ec53021_2689_1_85 ec53021_2689_1_89

@[reducible] noncomputable def ec53021_2689_1_139 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 13823999999)) ec53021_2689_1_138

@[reducible] noncomputable def ec53021_2689_1_140 :
    Nat :=
  Nat.add ec53021_2689_1_92 ec53021_2689_1_98

@[reducible] noncomputable def ec53021_2689_1_141 :
    Nat :=
  ec53021_2689_1_0 ec53021_2689_1_140

@[reducible] noncomputable def ec53021_2689_1_143 :
    Nat :=
  Nat.add ec53021_2689_1_106 ec53021_2689_1_101

@[reducible] noncomputable def ec53021_2689_1_144 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 1966079999)) ec53021_2689_1_143

@[reducible] noncomputable def ec53021_2689_1_145 :
    Nat :=
  Nat.add ec53021_2689_1_113 ec53021_2689_1_100

@[reducible] noncomputable def ec53021_2689_1_146 :
    Nat :=
  ec53021_2689_1_8 ec53021_2689_1_145

@[reducible] noncomputable def ec53021_2689_1_147 :
    Nat :=
  Nat.add ec53021_2689_1_131 ec53021_2689_1_78

@[reducible] noncomputable def ec53021_2689_1_148 :
    Nat :=
  Nat.add ec53021_2689_1_109 ec53021_2689_1_111

@[reducible] noncomputable def ec53021_2689_1_149 :
    Nat :=
  Nat.add ec53021_2689_1_82 ec53021_2689_1_129

@[reducible] noncomputable def ec53021_2689_1_150 :
    Nat :=
  Nat.add ec53021_2689_1_110 ec53021_2689_1_114

@[reducible] noncomputable def ec53021_2689_1_151 :
    Nat :=
  Nat.add ec53021_2689_1_119 ec53021_2689_1_103

@[reducible] noncomputable def ec53021_2689_1_152 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 3538943999899)) ec53021_2689_1_149

@[reducible] noncomputable def ec53021_2689_1_153 :
    Nat :=
  ec53021_2689_1_7 ec53021_2689_1_151

@[reducible] noncomputable def ec53021_2689_1_154 :
    Nat :=
  ec53021_2689_1_8 ec53021_2689_1_150

@[reducible] noncomputable def ec53021_2689_1_155 :
    Nat :=
  Nat.add ec53021_2689_1_112 ec53021_2689_1_121

@[reducible] noncomputable def ec53021_2689_1_156 :
    Nat :=
  Nat.add ec53021_2689_1_117 ec53021_2689_1_118

@[reducible] noncomputable def ec53021_2689_1_157 :
    Nat :=
  Nat.add ec53021_2689_1_107 ec53021_2689_1_129

@[reducible] noncomputable def ec53021_2689_1_158 :
    Nat :=
  ec53021_2689_1_8 ec53021_2689_1_155

@[reducible] noncomputable def ec53021_2689_1_159 :
    Nat :=
  ec53021_2689_1_7 ec53021_2689_1_156

theorem ec53021_2689_1_160 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_2689_1_64 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (ec53021_2689_1_68 P).1 (ec53021_2689_1_63 P).1 (ec53021_2689_1_120 P)

theorem ec53021_2689_1_161 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec53021_2689_1_19 ec53021_2689_1_76 ec53021_2689_1_4 ec53021_2689_1_35 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 4000004) ec53021_2689_1_19 ec53021_2689_1_76 ec53021_2689_1_4 ec53021_2689_1_55 ec53021_2689_1_35 ec53021_2689_1_93

@[reducible] noncomputable def ec53021_2689_1_162 :
    Nat :=
  Nat.add ec53021_2689_1_128 ec53021_2689_1_116

@[reducible] noncomputable def ec53021_2689_1_163 :
    Nat :=
  Nat.add ec53021_2689_1_123 ec53021_2689_1_126

@[reducible] noncomputable def ec53021_2689_1_164 :
    Nat :=
  ec53021_2689_1_7 ec53021_2689_1_162

@[reducible] noncomputable def ec53021_2689_1_165 :
    Nat :=
  ec53021_2689_1_8 ec53021_2689_1_163

@[reducible] noncomputable def ec53021_2689_1_166 :
    Nat :=
  Nat.add ec53021_2689_1_104 ec53021_2689_1_133

@[reducible] noncomputable def ec53021_2689_1_168 :
    Nat :=
  ec53021_2689_1_0 ec53021_2689_1_166

@[reducible] noncomputable def ec53021_2689_1_170 :
    Nat :=
  Nat.add ec53021_2689_1_108 ec53021_2689_1_148

@[reducible] noncomputable def ec53021_2689_1_171 :
    Nat :=
  ec53021_2689_1_8 ec53021_2689_1_170

@[reducible] noncomputable def ec53021_2689_1_172 :
    Nat :=
  Nat.add ec53021_2689_1_147 ec53021_2689_1_127

@[reducible] noncomputable def ec53021_2689_1_173 :
    Nat :=
  Nat.add ec53021_2689_1_135 ec53021_2689_1_141

@[reducible] noncomputable def ec53021_2689_1_174 :
    Nat :=
  ec53021_2689_1_7 ec53021_2689_1_172

@[reducible] noncomputable def ec53021_2689_1_175 :
    Nat :=
  Nat.add ec53021_2689_1_125 ec53021_2689_1_157

@[reducible] noncomputable def ec53021_2689_1_176 :
    Nat :=
  ec53021_2689_1_8 ec53021_2689_1_175

@[reducible] noncomputable def ec53021_2689_1_177 :
    Nat :=
  Nat.add ec53021_2689_1_152 ec53021_2689_1_136

@[reducible] noncomputable def ec53021_2689_1_179 :
    Nat :=
  Nat.add ec53021_2689_1_139 ec53021_2689_1_159

@[reducible] noncomputable def ec53021_2689_1_180 :
    Nat :=
  Nat.add ec53021_2689_1_144 ec53021_2689_1_154

@[reducible] noncomputable def ec53021_2689_1_181 :
    Nat :=
  Nat.add ec53021_2689_1_176 ec53021_2689_1_84

@[reducible] noncomputable def ec53021_2689_1_182 :
    Nat :=
  Nat.add ec53021_2689_1_168 ec53021_2689_1_153

@[reducible] noncomputable def ec53021_2689_1_185 :
    Nat :=
  Nat.add ec53021_2689_1_165 ec53021_2689_1_171

@[reducible] noncomputable def ec53021_2689_1_186 :
    Nat :=
  Nat.add ec53021_2689_1_164 ec53021_2689_1_174

@[reducible] noncomputable def ec53021_2689_1_189 :
    Nat :=
  Nat.add ec53021_2689_1_181 ec53021_2689_1_173

@[reducible] noncomputable def ec53021_2689_1_190 :
    Nat :=
  Nat.add ec53021_2689_1_177 ec53021_2689_1_179

@[reducible] noncomputable def ec53021_2689_1_191 :
    Nat :=
  Nat.add ec53021_2689_1_158 ec53021_2689_1_185

@[reducible] noncomputable def ec53021_2689_1_192 :
    Nat :=
  Nat.add ec53021_2689_1_146 ec53021_2689_1_186

@[reducible] noncomputable def ec53021_2689_1_198 :
    Nat :=
  Nat.add ec53021_2689_1_180 ec53021_2689_1_192

theorem ec53021_2689_1_199 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 119548600561724) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 119548600561724) ec53021_2689_1_69 (ec53021_2689_1_197 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 119548600561724) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 119548600561724) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 119548600561724) ec53021_2689_1_69 (ec53021_2689_1_197 P r) d t :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 119548600561724) ec53021_2689_1_69 (ec53021_2689_1_197 P r)

theorem ec53021_2689_1_200 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 119548600561724) ec53021_2689_1_69 (ec53021_2689_1_197 P r) ec53021_2689_1_69 (ec53021_2689_1_197 P r) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 119548600561724) ec53021_2689_1_69 (ec53021_2689_1_197 P r)

theorem ec53021_2689_1_202 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 119548600561724) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 119548600561724) ec53021_2689_1_69 (ec53021_2689_1_197 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 119548600561724) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 119548600561724) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 119548600561724) ec53021_2689_1_69 (ec53021_2689_1_197 P r)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_2689_1_69 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 119548600561724) ec53021_2689_1_69 (ec53021_2689_1_197 P r)

theorem ec53021_2689_1_203 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 119548600561724) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 119548600561724) ec53021_2689_1_69 (ec53021_2689_1_197 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 119548600561724) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 119548600561724) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 119548600561724) ec53021_2689_1_69 (ec53021_2689_1_197 P r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_2689_1_69 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 119548600561724) ec53021_2689_1_69 (ec53021_2689_1_197 P r)

theorem ec53021_2689_1_204 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2689_1_201 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2689_1_201 P r) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2689_1_201 P r) (Nat.add k l) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec53021_2689_1_201 P r)

theorem ec53021_2689_1_205 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2689_1_201 P r) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2689_1_201 P r) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2689_1_201 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec53021_2689_1_201 P r)

theorem ec53021_2689_1_206 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2689_1_201 P r) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2689_1_201 P r) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2689_1_201 P r) (Nat.add k l) (Bool.or s t) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec53021_2689_1_201 P r)

theorem ec53021_2689_1_207 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2689_1_201 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2689_1_201 P r) y l → @Eq.{1} Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2689_1_201 P r) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec53021_2689_1_201 P r)

theorem ec53021_2689_1_208 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2689_1_201 P r) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2689_1_201 P r) (Nat.mul (Nat.succ n) k) s :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec53021_2689_1_201 P r)

theorem ec53021_2689_1_209 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2689_1_201 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2689_1_201 P r) y l → @Eq.{1} Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2689_1_201 P r) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec53021_2689_1_201 P r)

theorem ec53021_2689_1_210 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2689_1_201 P r) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2689_1_201 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec53021_2689_1_201 P r)

theorem ec53021_2689_1_211 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2689_1_201 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2689_1_201 P r) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2689_1_201 P r) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec53021_2689_1_201 P r)

theorem ec53021_2689_1_212 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2689_1_201 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2689_1_201 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec53021_2689_1_201 P r)

@[reducible] noncomputable def ec53021_2689_1_213 :
    Nat :=
  Nat.add ec53021_2689_1_182 ec53021_2689_1_191

@[reducible] noncomputable def ec53021_2689_1_214 :
    Nat :=
  Nat.add ec53021_2689_1_189 ec53021_2689_1_198

@[reducible] noncomputable def ec53021_2689_1_215 :
    Nat :=
  Nat.add ec53021_2689_1_190 ec53021_2689_1_213

theorem ec53021_2689_1_216 :
    @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53021_2689_1_55 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 4000004) ec53021_2689_1_19 ec53021_2689_1_76 (Nat.add ec53021_2689_1_37 ec53021_2689_1_43) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53021_2689_1_55 (nat_lit 0) (ec53021_2689_1_20 ec53021_2689_1_4) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec53021_2689_1_95) (ec53021_2689_1_96 ec53021_2689_1_4 ec53021_2689_1_55 ec53021_2689_1_35 ec53021_2689_1_93) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec53021_2689_1_95 ec53021_2689_1_37 ec53021_2689_1_43 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec53021_2689_1_95 ec53021_2689_1_33 Bool.true (nat_lit 999999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec53021_2689_1_95 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53021_2689_1_21 (nat_lit 0) ec53021_2689_1_28 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec53021_2689_1_95) (ec53021_2689_1_97 (nat_lit 1) ec53021_2689_1_21 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004)) ec53021_2689_1_161) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec53021_2689_1_95 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000000) ec53021_2689_1_21) ec53021_2689_1_55 ec53021_2689_1_30 ec53021_2689_1_31 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec53021_2689_1_95 ec53021_2689_1_21 ec53021_2689_1_24 (nat_lit 1000000) (ec53021_2689_1_96 (nat_lit 1) ec53021_2689_1_21 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004)) ec53021_2689_1_161)) (ec53021_2689_1_97 ec53021_2689_1_4 ec53021_2689_1_55 ec53021_2689_1_35 ec53021_2689_1_93) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec53021_2689_1_55 ec53021_2689_1_21 Bool.false (nat_lit 1000000) (nat_lit 0) ec53021_2689_1_53)))

theorem ec53021_2689_1_217 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 119548600561724) ec53021_2689_1_69 (ec53021_2689_1_197 P r) ec53021_2689_1_67 (ec53021_2689_1_196 P r) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2689_1_199 P r ec53021_2689_1_67 ec53021_2689_1_10 (ec53021_2689_1_196 P r) (ec53021_2689_1_200 P r)

theorem ec53021_2689_1_218 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 119548600561724) ec53021_2689_1_69 (ec53021_2689_1_197 P r)) ec53021_2689_1_10 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_2689_1_69 ec53021_2689_1_67) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2689_1_202 P r ec53021_2689_1_67 ec53021_2689_1_10 (ec53021_2689_1_196 P r) (ec53021_2689_1_200 P r)

theorem ec53021_2689_1_219 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 119548600561724) ec53021_2689_1_69 (ec53021_2689_1_197 P r) ec53021_2689_1_65 (ec53021_2689_1_195 P r) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2689_1_199 P r ec53021_2689_1_65 ec53021_2689_1_9 (ec53021_2689_1_195 P r) (ec53021_2689_1_217 P r)

theorem ec53021_2689_1_220 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 119548600561724) ec53021_2689_1_69 (ec53021_2689_1_197 P r) ec53021_2689_1_62 (ec53021_2689_1_194 P r) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2689_1_199 P r ec53021_2689_1_62 (ec53021_2689_1_124 P) (ec53021_2689_1_194 P r) (ec53021_2689_1_219 P r)

theorem ec53021_2689_1_221 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 119548600561724) ec53021_2689_1_69 (ec53021_2689_1_197 P r) ec53021_2689_1_60 (ec53021_2689_1_193 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2689_1_199 P r ec53021_2689_1_60 (ec53021_2689_1_18 P r) (ec53021_2689_1_193 P) (ec53021_2689_1_220 P r)

theorem ec53021_2689_1_222 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 119548600561724) ec53021_2689_1_69 (ec53021_2689_1_197 P r) ec53021_2689_1_57 (ec53021_2689_1_188 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2689_1_199 P r ec53021_2689_1_57 (ec53021_2689_1_26 P) (ec53021_2689_1_188 P) (ec53021_2689_1_221 P r)

theorem ec53021_2689_1_223 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 119548600561724) ec53021_2689_1_69 (ec53021_2689_1_197 P r) ec53021_2689_1_54 (ec53021_2689_1_187 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2689_1_199 P r ec53021_2689_1_54 ec53021_2689_1_56 (ec53021_2689_1_187 P) (ec53021_2689_1_222 P r)

theorem ec53021_2689_1_224 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 119548600561724) ec53021_2689_1_69 (ec53021_2689_1_197 P r) ec53021_2689_1_52 (ec53021_2689_1_184 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2689_1_199 P r ec53021_2689_1_52 (ec53021_2689_1_61 P) (ec53021_2689_1_184 P) (ec53021_2689_1_223 P r)

theorem ec53021_2689_1_225 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2689_1_201 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 300) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P))) ec53021_2689_1_100 → @Eq.{1} Real (ec53021_2689_1_61 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 300) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P))) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2689_1_201 P r) (Nat.add ec53021_2689_1_113 ec53021_2689_1_100) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2689_1_207 P r (ec53021_2689_1_61 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 300) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P))) ec53021_2689_1_113 ec53021_2689_1_100 (ec53021_2689_1_203 P r ec53021_2689_1_52 (ec53021_2689_1_61 P) (ec53021_2689_1_184 P) (ec53021_2689_1_223 P r))

theorem ec53021_2689_1_226 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 119548600561724) ec53021_2689_1_69 (ec53021_2689_1_197 P r) ec53021_2689_1_48 (ec53021_2689_1_183 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2689_1_199 P r ec53021_2689_1_48 (ec53021_2689_1_11 P) (ec53021_2689_1_183 P) (ec53021_2689_1_224 P r)

theorem ec53021_2689_1_227 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 119548600561724) ec53021_2689_1_69 (ec53021_2689_1_197 P r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53021_2689_1_11 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_2689_1_69 ec53021_2689_1_48) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2689_1_203 P r ec53021_2689_1_48 (ec53021_2689_1_11 P) (ec53021_2689_1_183 P) (ec53021_2689_1_224 P r)

theorem ec53021_2689_1_228 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 119548600561724) ec53021_2689_1_69 (ec53021_2689_1_197 P r)) (ec53021_2689_1_11 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_2689_1_69 ec53021_2689_1_48) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2689_1_202 P r ec53021_2689_1_48 (ec53021_2689_1_11 P) (ec53021_2689_1_183 P) (ec53021_2689_1_224 P r)

theorem ec53021_2689_1_229 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2689_1_201 P r) (ec53021_2689_1_18 P r) ec53021_2689_1_121 → @LT.lt.{0} Real Real.instLT (ec53021_2689_1_11 P) (ec53021_2689_1_18 P r) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2689_1_201 P r) (Nat.add ec53021_2689_1_112 ec53021_2689_1_121) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2689_1_204 P r (ec53021_2689_1_11 P) (ec53021_2689_1_18 P r) ec53021_2689_1_112 ec53021_2689_1_121 (ec53021_2689_1_227 P r)

theorem ec53021_2689_1_230 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 119548600561724) ec53021_2689_1_69 (ec53021_2689_1_197 P r) ec53021_2689_1_42 (ec53021_2689_1_178 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2689_1_199 P r ec53021_2689_1_42 (ec53021_2689_1_66 P) (ec53021_2689_1_178 P) (ec53021_2689_1_226 P r)

theorem ec53021_2689_1_231 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 119548600561724) ec53021_2689_1_69 (ec53021_2689_1_197 P r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53021_2689_1_66 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_2689_1_69 ec53021_2689_1_42) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2689_1_203 P r ec53021_2689_1_42 (ec53021_2689_1_66 P) (ec53021_2689_1_178 P) (ec53021_2689_1_226 P r)

theorem ec53021_2689_1_232 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 119548600561724) ec53021_2689_1_69 (ec53021_2689_1_197 P r)) (ec53021_2689_1_66 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_2689_1_69 ec53021_2689_1_42) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2689_1_202 P r ec53021_2689_1_42 (ec53021_2689_1_66 P) (ec53021_2689_1_178 P) (ec53021_2689_1_226 P r)

theorem ec53021_2689_1_233 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), @LE.le.{0} Real Real.instLE (ec53021_2689_1_18 P r) (ec53021_2689_1_124 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2689_1_201 P r) (Nat.add ec53021_2689_1_123 ec53021_2689_1_126) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2689_1_211 P r (ec53021_2689_1_18 P r) (ec53021_2689_1_124 P) ec53021_2689_1_123 ec53021_2689_1_126 (ec53021_2689_1_203 P r ec53021_2689_1_60 (ec53021_2689_1_18 P r) (ec53021_2689_1_193 P) (ec53021_2689_1_220 P r)) (ec53021_2689_1_202 P r ec53021_2689_1_62 (ec53021_2689_1_124 P) (ec53021_2689_1_194 P r) (ec53021_2689_1_219 P r))

theorem ec53021_2689_1_234 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2689_1_201 P r) (ec53021_2689_1_11 P) ec53021_2689_1_111 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2689_1_201 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53021_2689_1_66 P) (ec53021_2689_1_11 P)) (Nat.add ec53021_2689_1_109 ec53021_2689_1_111) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2689_1_205 P r (ec53021_2689_1_66 P) (ec53021_2689_1_11 P) ec53021_2689_1_109 ec53021_2689_1_111 (ec53021_2689_1_232 P r)

theorem ec53021_2689_1_235 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2689_1_201 P r) (ec53021_2689_1_61 P) ec53021_2689_1_114 → @Eq.{1} Real (ec53021_2689_1_66 P) (ec53021_2689_1_61 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2689_1_201 P r) (Nat.add ec53021_2689_1_110 ec53021_2689_1_114) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2689_1_207 P r (ec53021_2689_1_66 P) (ec53021_2689_1_61 P) ec53021_2689_1_110 ec53021_2689_1_114 (ec53021_2689_1_231 P r)

theorem ec53021_2689_1_236 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 119548600561724) ec53021_2689_1_69 (ec53021_2689_1_197 P r)) (ec53021_2689_1_83 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_2689_1_69 ec53021_2689_1_40) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2689_1_202 P r ec53021_2689_1_40 (ec53021_2689_1_83 P) (ec53021_2689_1_169 P) (ec53021_2689_1_230 P r)

theorem ec53021_2689_1_237 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 119548600561724) ec53021_2689_1_69 (ec53021_2689_1_197 P r) ec53021_2689_1_40 (ec53021_2689_1_169 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2689_1_199 P r ec53021_2689_1_40 (ec53021_2689_1_83 P) (ec53021_2689_1_169 P) (ec53021_2689_1_230 P r)

theorem ec53021_2689_1_238 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 119548600561724) ec53021_2689_1_69 (ec53021_2689_1_197 P r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53021_2689_1_83 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_2689_1_69 ec53021_2689_1_40) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2689_1_203 P r ec53021_2689_1_40 (ec53021_2689_1_83 P) (ec53021_2689_1_169 P) (ec53021_2689_1_230 P r)

theorem ec53021_2689_1_239 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), @Eq.{1} Real ec53021_2689_1_56 ec53021_2689_1_9 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2689_1_201 P r) (Nat.add ec53021_2689_1_128 ec53021_2689_1_116) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2689_1_209 P r ec53021_2689_1_9 ec53021_2689_1_56 ec53021_2689_1_128 ec53021_2689_1_116 (ec53021_2689_1_203 P r ec53021_2689_1_65 ec53021_2689_1_9 (ec53021_2689_1_195 P r) (ec53021_2689_1_217 P r)) (ec53021_2689_1_202 P r ec53021_2689_1_54 ec53021_2689_1_56 (ec53021_2689_1_187 P) (ec53021_2689_1_222 P r))

theorem ec53021_2689_1_240 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2689_1_201 P r) (Nat.add ec53021_2689_1_128 ec53021_2689_1_116) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2689_1_239 P r (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.liftUnit Bool.false ec53021_2689_1_55 Bool.false (nat_lit 1000000) (nat_lit 1) ec53021_2689_1_53)

theorem ec53021_2689_1_241 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 119548600561724) ec53021_2689_1_69 (ec53021_2689_1_197 P r) ec53021_2689_1_39 (ec53021_2689_1_167 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2689_1_199 P r ec53021_2689_1_39 (ec53021_2689_1_17 P) (ec53021_2689_1_167 P) (ec53021_2689_1_237 P r)

theorem ec53021_2689_1_242 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 119548600561724) ec53021_2689_1_69 (ec53021_2689_1_197 P r)) (ec53021_2689_1_17 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_2689_1_69 ec53021_2689_1_39) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2689_1_202 P r ec53021_2689_1_39 (ec53021_2689_1_17 P) (ec53021_2689_1_167 P) (ec53021_2689_1_237 P r)

theorem ec53021_2689_1_243 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 119548600561724) ec53021_2689_1_69 (ec53021_2689_1_197 P r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53021_2689_1_17 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_2689_1_69 ec53021_2689_1_39) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2689_1_203 P r ec53021_2689_1_39 (ec53021_2689_1_17 P) (ec53021_2689_1_167 P) (ec53021_2689_1_237 P r)

theorem ec53021_2689_1_244 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2689_1_201 P r) ec53021_2689_1_10 ec53021_2689_1_129 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2689_1_201 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53021_2689_1_83 P) ec53021_2689_1_10) (Nat.add ec53021_2689_1_107 ec53021_2689_1_129) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2689_1_205 P r (ec53021_2689_1_83 P) ec53021_2689_1_10 ec53021_2689_1_107 ec53021_2689_1_129 (ec53021_2689_1_236 P r)

theorem ec53021_2689_1_245 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2689_1_201 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53021_2689_1_66 P) (ec53021_2689_1_11 P)) ec53021_2689_1_148 → @Eq.{1} Real (ec53021_2689_1_83 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53021_2689_1_66 P) (ec53021_2689_1_11 P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2689_1_201 P r) (Nat.add ec53021_2689_1_108 ec53021_2689_1_148) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2689_1_207 P r (ec53021_2689_1_83 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53021_2689_1_66 P) (ec53021_2689_1_11 P)) ec53021_2689_1_108 ec53021_2689_1_148 (ec53021_2689_1_238 P r)

theorem ec53021_2689_1_247 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2689_1_201 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 300) (ec53021_2689_1_17 P))) (Nat.mul (nat_lit 300) ec53021_2689_1_105) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2689_1_212 P r (ec53021_2689_1_17 P) ec53021_2689_1_105 (nat_lit 300) (ec53021_2689_1_243 P r)

theorem ec53021_2689_1_248 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 119548600561724) ec53021_2689_1_69 (ec53021_2689_1_197 P r) ec53021_2689_1_38 (ec53021_2689_1_142 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2689_1_199 P r ec53021_2689_1_38 (ec53021_2689_1_49 P) (ec53021_2689_1_142 P) (ec53021_2689_1_241 P r)

theorem ec53021_2689_1_249 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 119548600561724) ec53021_2689_1_69 (ec53021_2689_1_197 P r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53021_2689_1_49 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_2689_1_69 ec53021_2689_1_38) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2689_1_203 P r ec53021_2689_1_38 (ec53021_2689_1_49 P) (ec53021_2689_1_142 P) (ec53021_2689_1_241 P r)

theorem ec53021_2689_1_250 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 119548600561724) ec53021_2689_1_69 (ec53021_2689_1_197 P r)) (ec53021_2689_1_49 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_2689_1_69 ec53021_2689_1_38) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2689_1_202 P r ec53021_2689_1_38 (ec53021_2689_1_49 P) (ec53021_2689_1_142 P) (ec53021_2689_1_241 P r)

theorem ec53021_2689_1_252 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2689_1_201 P r) (ec53021_2689_1_49 P) ec53021_2689_1_101 → @Eq.{1} Real (ec53021_2689_1_49 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 300) (ec53021_2689_1_17 P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2689_1_201 P r) (Nat.add ec53021_2689_1_106 ec53021_2689_1_101) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2689_1_209 P r (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 300) (ec53021_2689_1_17 P)) (ec53021_2689_1_49 P) ec53021_2689_1_106 ec53021_2689_1_101 (ec53021_2689_1_247 P r)

theorem ec53021_2689_1_253 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2689_1_201 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec53021_2689_1_49 P))) (Nat.mul (nat_lit 65536) ec53021_2689_1_102) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2689_1_212 P r (ec53021_2689_1_49 P) ec53021_2689_1_102 (nat_lit 65536) (ec53021_2689_1_249 P r)

theorem ec53021_2689_1_254 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 119548600561724) ec53021_2689_1_69 (ec53021_2689_1_197 P r)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_2689_1_69 ec53021_2689_1_34) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2689_1_202 P r ec53021_2689_1_34 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (ec53021_2689_1_137 P) (ec53021_2689_1_248 P r)

theorem ec53021_2689_1_255 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 119548600561724) ec53021_2689_1_69 (ec53021_2689_1_197 P r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_2689_1_69 ec53021_2689_1_34) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2689_1_203 P r ec53021_2689_1_34 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (ec53021_2689_1_137 P) (ec53021_2689_1_248 P r)

theorem ec53021_2689_1_256 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 119548600561724) ec53021_2689_1_69 (ec53021_2689_1_197 P r) ec53021_2689_1_34 (ec53021_2689_1_137 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2689_1_199 P r ec53021_2689_1_34 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (ec53021_2689_1_137 P) (ec53021_2689_1_248 P r)

theorem ec53021_2689_1_257 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2689_1_201 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53021_2689_1_83 P) ec53021_2689_1_10) (Nat.add ec53021_2689_1_107 ec53021_2689_1_129) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2689_1_244 P r (ec53021_2689_1_218 P r)

theorem ec53021_2689_1_258 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2689_1_201 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 300) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P))) (Nat.mul (nat_lit 300) ec53021_2689_1_99) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2689_1_212 P r (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) ec53021_2689_1_99 (nat_lit 300) (ec53021_2689_1_255 P r)

theorem ec53021_2689_1_259 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 119548600561724) ec53021_2689_1_69 (ec53021_2689_1_197 P r) ec53021_2689_1_32 ec53021_2689_1_115 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2689_1_199 P r ec53021_2689_1_32 (ec53021_2689_1_45 P) ec53021_2689_1_115 (ec53021_2689_1_256 P r)

theorem ec53021_2689_1_260 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 119548600561724) ec53021_2689_1_69 (ec53021_2689_1_197 P r)) (ec53021_2689_1_45 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_2689_1_69 ec53021_2689_1_32) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2689_1_202 P r ec53021_2689_1_32 (ec53021_2689_1_45 P) ec53021_2689_1_115 (ec53021_2689_1_256 P r)

theorem ec53021_2689_1_261 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 119548600561724) ec53021_2689_1_69 (ec53021_2689_1_197 P r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53021_2689_1_45 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_2689_1_69 ec53021_2689_1_32) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2689_1_203 P r ec53021_2689_1_32 (ec53021_2689_1_45 P) ec53021_2689_1_115 (ec53021_2689_1_256 P r)

theorem ec53021_2689_1_262 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2689_1_201 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53021_2689_1_45 P) ec53021_2689_1_29) ec53021_2689_1_133 → @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec53021_2689_1_49 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53021_2689_1_45 P) ec53021_2689_1_29) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2689_1_201 P r) (Nat.add ec53021_2689_1_104 ec53021_2689_1_133) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2689_1_204 P r (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec53021_2689_1_49 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53021_2689_1_45 P) ec53021_2689_1_29) ec53021_2689_1_104 ec53021_2689_1_133 (ec53021_2689_1_253 P r)

theorem ec53021_2689_1_263 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), @LE.le.{0} Real Real.instLE ec53021_2689_1_56 (ec53021_2689_1_26 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2689_1_201 P r) (Nat.add ec53021_2689_1_117 ec53021_2689_1_118) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2689_1_211 P r ec53021_2689_1_56 (ec53021_2689_1_26 P) ec53021_2689_1_117 ec53021_2689_1_118 (ec53021_2689_1_203 P r ec53021_2689_1_54 ec53021_2689_1_56 (ec53021_2689_1_187 P) (ec53021_2689_1_222 P r)) (ec53021_2689_1_202 P r ec53021_2689_1_57 (ec53021_2689_1_26 P) (ec53021_2689_1_188 P) (ec53021_2689_1_221 P r))

theorem ec53021_2689_1_264 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 119548600561724) ec53021_2689_1_69 (ec53021_2689_1_197 P r) ec53021_2689_1_25 ec53021_2689_1_94 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2689_1_199 P r ec53021_2689_1_25 ec53021_2689_1_13 ec53021_2689_1_94 (ec53021_2689_1_259 P r)

theorem ec53021_2689_1_265 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 119548600561724) ec53021_2689_1_69 (ec53021_2689_1_197 P r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec53021_2689_1_13) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_2689_1_69 ec53021_2689_1_25) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2689_1_203 P r ec53021_2689_1_25 ec53021_2689_1_13 ec53021_2689_1_94 (ec53021_2689_1_259 P r)

theorem ec53021_2689_1_266 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 119548600561724) ec53021_2689_1_69 (ec53021_2689_1_197 P r)) ec53021_2689_1_13 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_2689_1_69 ec53021_2689_1_25) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2689_1_202 P r ec53021_2689_1_25 ec53021_2689_1_13 ec53021_2689_1_94 (ec53021_2689_1_259 P r)

theorem ec53021_2689_1_267 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2689_1_201 P r) ec53021_2689_1_29 ec53021_2689_1_74 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2689_1_201 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53021_2689_1_45 P) ec53021_2689_1_29) (Nat.add ec53021_2689_1_90 ec53021_2689_1_74) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2689_1_205 P r (ec53021_2689_1_45 P) ec53021_2689_1_29 ec53021_2689_1_90 ec53021_2689_1_74 (ec53021_2689_1_260 P r)

theorem ec53021_2689_1_268 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2689_1_201 P r) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) ec53021_2689_1_98 → @LE.le.{0} Real Real.instLE (ec53021_2689_1_45 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2689_1_201 P r) (Nat.add ec53021_2689_1_92 ec53021_2689_1_98) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2689_1_211 P r (ec53021_2689_1_45 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) ec53021_2689_1_92 ec53021_2689_1_98 (ec53021_2689_1_261 P r)

theorem ec53021_2689_1_269 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), @LT.lt.{0} Real Real.instLT (ec53021_2689_1_11 P) (ec53021_2689_1_18 P r) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2689_1_201 P r) (Nat.add ec53021_2689_1_112 ec53021_2689_1_121) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2689_1_229 P r (ec53021_2689_1_202 P r ec53021_2689_1_60 (ec53021_2689_1_18 P r) (ec53021_2689_1_193 P) (ec53021_2689_1_220 P r))

theorem ec53021_2689_1_270 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 119548600561724) ec53021_2689_1_69 (ec53021_2689_1_197 P r) ec53021_2689_1_15 ec53021_2689_1_46 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2689_1_199 P r ec53021_2689_1_15 ec53021_2689_1_47 ec53021_2689_1_46 (ec53021_2689_1_264 P r)

theorem ec53021_2689_1_271 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 119548600561724) ec53021_2689_1_69 (ec53021_2689_1_197 P r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec53021_2689_1_47) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_2689_1_69 ec53021_2689_1_15) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2689_1_203 P r ec53021_2689_1_15 ec53021_2689_1_47 ec53021_2689_1_46 (ec53021_2689_1_264 P r)

theorem ec53021_2689_1_272 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 119548600561724) ec53021_2689_1_69 (ec53021_2689_1_197 P r)) ec53021_2689_1_47 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_2689_1_69 ec53021_2689_1_15) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2689_1_202 P r ec53021_2689_1_15 ec53021_2689_1_47 ec53021_2689_1_46 (ec53021_2689_1_264 P r)

theorem ec53021_2689_1_273 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2689_1_201 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec53021_2689_1_13)) (Nat.mul (nat_lit 6) ec53021_2689_1_88) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2689_1_212 P r ec53021_2689_1_13 ec53021_2689_1_88 (nat_lit 6) (ec53021_2689_1_265 P r)

theorem ec53021_2689_1_274 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2689_1_201 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec53021_2689_1_13) (Nat.mul (nat_lit 256) ec53021_2689_1_86) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2689_1_210 P r ec53021_2689_1_13 ec53021_2689_1_86 (nat_lit 256) (ec53021_2689_1_266 P r)

theorem ec53021_2689_1_275 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2689_1_201 P r) (Nat.add ec53021_2689_1_117 ec53021_2689_1_118) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2689_1_263 P r (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false ec53021_2689_1_55 (ec53021_2689_1_16 P) (ec53021_2689_1_58 P) ec53021_2689_1_216)

theorem ec53021_2689_1_276 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 119548600561724) ec53021_2689_1_69 (ec53021_2689_1_197 P r) ec53021_2689_1_1 ec53021_2689_1_36 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2689_1_199 P r ec53021_2689_1_1 ec53021_2689_1_12 ec53021_2689_1_36 (ec53021_2689_1_270 P r)

theorem ec53021_2689_1_278 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 119548600561724) ec53021_2689_1_69 (ec53021_2689_1_197 P r)) ec53021_2689_1_12 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_2689_1_69 ec53021_2689_1_1) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2689_1_202 P r ec53021_2689_1_1 ec53021_2689_1_12 ec53021_2689_1_36 (ec53021_2689_1_270 P r)

theorem ec53021_2689_1_279 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2689_1_201 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec53021_2689_1_47) (Nat.mul (nat_lit 100) ec53021_2689_1_81) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2689_1_210 P r ec53021_2689_1_47 ec53021_2689_1_81 (nat_lit 100) (ec53021_2689_1_272 P r)

theorem ec53021_2689_1_280 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2689_1_201 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec53021_2689_1_47)) (Nat.mul (nat_lit 594) ec53021_2689_1_82) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2689_1_212 P r ec53021_2689_1_47 ec53021_2689_1_82 (nat_lit 594) (ec53021_2689_1_271 P r)

theorem ec53021_2689_1_281 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2689_1_201 P r) ec53021_2689_1_12 ec53021_2689_1_77 → @Eq.{1} Real ec53021_2689_1_12 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec53021_2689_1_13) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2689_1_201 P r) (Nat.add ec53021_2689_1_91 ec53021_2689_1_77) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2689_1_209 P r (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec53021_2689_1_13) ec53021_2689_1_12 ec53021_2689_1_91 ec53021_2689_1_77 (ec53021_2689_1_273 P r)

theorem ec53021_2689_1_282 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2689_1_201 P r) ec53021_2689_1_10 ec53021_2689_1_129 → @Eq.{1} Real ec53021_2689_1_10 ec53021_2689_1_47 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2689_1_201 P r) (Nat.add ec53021_2689_1_82 ec53021_2689_1_129) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2689_1_209 P r ec53021_2689_1_47 ec53021_2689_1_10 ec53021_2689_1_82 ec53021_2689_1_129 (ec53021_2689_1_271 P r)

theorem ec53021_2689_1_283 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2689_1_201 P r) (Nat.mul (Nat.succ (nat_lit 589823999999)) ec53021_2689_1_156) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2689_1_208 P r ec53021_2689_1_156 Bool.false (nat_lit 589823999999) (ec53021_2689_1_275 P r)

theorem ec53021_2689_1_284 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 119548600561724) ec53021_2689_1_69 (ec53021_2689_1_197 P r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec53021_2689_1_21) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_2689_1_69 (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2689_1_203 P r (nat_lit 1) ec53021_2689_1_21 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 119548600561724)) (ec53021_2689_1_276 P r)

theorem ec53021_2689_1_285 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 119548600561724) ec53021_2689_1_69 (ec53021_2689_1_197 P r)) ec53021_2689_1_21 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_2689_1_69 (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2689_1_202 P r (nat_lit 1) ec53021_2689_1_21 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 119548600561724)) (ec53021_2689_1_276 P r)

theorem ec53021_2689_1_286 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2689_1_201 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec53021_2689_1_13) ec53021_2689_1_89 → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec53021_2689_1_47) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec53021_2689_1_13) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2689_1_201 P r) (Nat.add ec53021_2689_1_85 ec53021_2689_1_89) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2689_1_211 P r (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec53021_2689_1_47) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec53021_2689_1_13) ec53021_2689_1_85 ec53021_2689_1_89 (ec53021_2689_1_280 P r)

theorem ec53021_2689_1_287 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2689_1_201 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec53021_2689_1_21) (Nat.mul (nat_lit 1048576) ec53021_2689_1_72) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2689_1_210 P r ec53021_2689_1_21 ec53021_2689_1_72 (nat_lit 1048576) (ec53021_2689_1_285 P r)

theorem ec53021_2689_1_288 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2689_1_201 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec53021_2689_1_21)) (Nat.mul (nat_lit 69) ec53021_2689_1_73) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2689_1_212 P r ec53021_2689_1_21 ec53021_2689_1_73 (nat_lit 69) (ec53021_2689_1_284 P r)

theorem ec53021_2689_1_289 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53021_2689_1_21 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2689_1_201 P r) (Nat.add (nat_lit 0) ec53021_2689_1_72) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2689_1_204 P r OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53021_2689_1_21 (nat_lit 0) ec53021_2689_1_72 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec53021_2689_1_201 P r)) (ec53021_2689_1_285 P r)

theorem ec53021_2689_1_290 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2689_1_201 P r) (Nat.add (nat_lit 0) ec53021_2689_1_72) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2689_1_289 P r OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule

theorem ec53021_2689_1_291 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), @Eq.{1} Real ec53021_2689_1_10 ec53021_2689_1_47 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2689_1_201 P r) (Nat.add ec53021_2689_1_82 ec53021_2689_1_129) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2689_1_282 P r (ec53021_2689_1_218 P r)

theorem ec53021_2689_1_292 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2689_1_201 P r) (Nat.add ec53021_2689_1_82 ec53021_2689_1_129) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2689_1_291 P r (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.false)

theorem ec53021_2689_1_293 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2689_1_201 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec53021_2689_1_47) ec53021_2689_1_87 → @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec53021_2689_1_21) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec53021_2689_1_47) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2689_1_201 P r) (Nat.add ec53021_2689_1_75 ec53021_2689_1_87) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2689_1_204 P r (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec53021_2689_1_21) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec53021_2689_1_47) ec53021_2689_1_75 ec53021_2689_1_87 (ec53021_2689_1_288 P r)

theorem ec53021_2689_1_294 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2689_1_201 P r) (Nat.mul (Nat.succ (nat_lit 8076318719930)) ec53021_2689_1_80) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2689_1_208 P r ec53021_2689_1_80 Bool.true (nat_lit 8076318719930) (ec53021_2689_1_290 P r)

theorem ec53021_2689_1_295 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2689_1_201 P r) (Nat.mul (Nat.succ (nat_lit 3538943999899)) ec53021_2689_1_149) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2689_1_208 P r ec53021_2689_1_149 Bool.false (nat_lit 3538943999899) (ec53021_2689_1_292 P r)

theorem ec53021_2689_1_296 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), @Eq.{1} Real (ec53021_2689_1_124 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53021_2689_1_83 P) ec53021_2689_1_10) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2689_1_201 P r) (Nat.add ec53021_2689_1_125 ec53021_2689_1_157) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2689_1_207 P r (ec53021_2689_1_124 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53021_2689_1_83 P) ec53021_2689_1_10) ec53021_2689_1_125 ec53021_2689_1_157 (ec53021_2689_1_203 P r ec53021_2689_1_62 (ec53021_2689_1_124 P) (ec53021_2689_1_194 P r) (ec53021_2689_1_219 P r)) (ec53021_2689_1_257 P r)

theorem ec53021_2689_1_297 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), @LE.le.{0} Real Real.instLE (ec53021_2689_1_26 P) (ec53021_2689_1_17 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2689_1_201 P r) (Nat.add ec53021_2689_1_119 ec53021_2689_1_103) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2689_1_211 P r (ec53021_2689_1_26 P) (ec53021_2689_1_17 P) ec53021_2689_1_119 ec53021_2689_1_103 (ec53021_2689_1_203 P r ec53021_2689_1_57 (ec53021_2689_1_26 P) (ec53021_2689_1_188 P) (ec53021_2689_1_221 P r)) (ec53021_2689_1_242 P r)

theorem ec53021_2689_1_298 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2689_1_201 P r) (Nat.add ec53021_2689_1_125 ec53021_2689_1_157) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2689_1_296 P r ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift Bool.false (ec53021_2689_1_122 P) (ec53021_2689_1_79 P) Bool.false (nat_lit 2) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec53021_2689_1_41 (ec53021_2689_1_79 P) Bool.false (nat_lit 2) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 2))) (@Eq.refl.{1} Bool Bool.true)).1 (ec53021_2689_1_160 P))

theorem ec53021_2689_1_299 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), @Eq.{1} Real (ec53021_2689_1_66 P) (ec53021_2689_1_61 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2689_1_201 P r) (Nat.add ec53021_2689_1_110 ec53021_2689_1_114) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2689_1_235 P r (ec53021_2689_1_202 P r ec53021_2689_1_52 (ec53021_2689_1_61 P) (ec53021_2689_1_184 P) (ec53021_2689_1_223 P r))

theorem ec53021_2689_1_300 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2689_1_201 P r) (Nat.add ec53021_2689_1_110 ec53021_2689_1_114) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2689_1_299 P r (ec53021_2689_1_63 P).2

theorem ec53021_2689_1_302 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2689_1_201 P r) ec53021_2689_1_136 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2689_1_201 P r) (Nat.add ec53021_2689_1_152 ec53021_2689_1_136) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2689_1_206 P r ec53021_2689_1_152 ec53021_2689_1_136 Bool.false Bool.false (ec53021_2689_1_295 P r)

theorem ec53021_2689_1_303 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2689_1_201 P r) (Nat.mul (Nat.succ (nat_lit 99)) ec53021_2689_1_175) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2689_1_208 P r ec53021_2689_1_175 Bool.false (nat_lit 99) (ec53021_2689_1_298 P r)

theorem ec53021_2689_1_304 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2689_1_201 P r) (Nat.mul (Nat.succ (nat_lit 99)) ec53021_2689_1_150) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2689_1_208 P r ec53021_2689_1_150 Bool.false (nat_lit 99) (ec53021_2689_1_300 P r)

theorem ec53021_2689_1_305 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2689_1_201 P r) (Nat.add ec53021_2689_1_119 ec53021_2689_1_103) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2689_1_297 P r (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false (ec53021_2689_1_16 P) (ec53021_2689_1_3 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.scale_bounds P).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53021_2689_1_55 (ec53021_2689_1_16 P) ec53021_2689_1_216 (ec53021_2689_1_58 P)))

theorem ec53021_2689_1_307 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2689_1_201 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53021_2689_1_66 P) (ec53021_2689_1_11 P)) (Nat.add ec53021_2689_1_109 ec53021_2689_1_111) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2689_1_234 P r (ec53021_2689_1_228 P r)

theorem ec53021_2689_1_308 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2689_1_201 P r) ec53021_2689_1_84 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2689_1_201 P r) (Nat.add ec53021_2689_1_176 ec53021_2689_1_84) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2689_1_206 P r ec53021_2689_1_176 ec53021_2689_1_84 Bool.false Bool.true (ec53021_2689_1_303 P r)

theorem ec53021_2689_1_309 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2689_1_201 P r) (Nat.mul (Nat.succ (nat_lit 589823999999)) ec53021_2689_1_151) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2689_1_208 P r ec53021_2689_1_151 Bool.false (nat_lit 589823999999) (ec53021_2689_1_305 P r)

theorem ec53021_2689_1_310 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), @Eq.{1} Real (ec53021_2689_1_61 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 300) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P))) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2689_1_201 P r) (Nat.add ec53021_2689_1_113 ec53021_2689_1_100) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2689_1_225 P r (ec53021_2689_1_258 P r)

theorem ec53021_2689_1_311 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2689_1_201 P r) (Nat.add ec53021_2689_1_113 ec53021_2689_1_100) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2689_1_310 P r (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec53021_2689_1_61 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) Bool.true (nat_lit 300) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec53021_2689_1_50 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) Bool.true (nat_lit 300) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.negate ec53021_2689_1_44 Bool.false (nat_lit 300) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 300)))))

theorem ec53021_2689_1_314 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2689_1_201 P r) (Nat.mul (Nat.succ (nat_lit 99)) ec53021_2689_1_145) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2689_1_208 P r ec53021_2689_1_145 Bool.false (nat_lit 99) (ec53021_2689_1_311 P r)

theorem ec53021_2689_1_316 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2689_1_201 P r) ec53021_2689_1_186 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2689_1_201 P r) (Nat.add ec53021_2689_1_146 ec53021_2689_1_186) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2689_1_206 P r ec53021_2689_1_146 ec53021_2689_1_186 Bool.false Bool.false (ec53021_2689_1_314 P r)

theorem ec53021_2689_1_317 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), @Eq.{1} Real (ec53021_2689_1_49 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 300) (ec53021_2689_1_17 P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2689_1_201 P r) (Nat.add ec53021_2689_1_106 ec53021_2689_1_101) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2689_1_252 P r (ec53021_2689_1_250 P r)

theorem ec53021_2689_1_318 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2689_1_201 P r) (Nat.add ec53021_2689_1_106 ec53021_2689_1_101) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2689_1_317 P r (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.false (ec53021_2689_1_3 P) ec53021_2689_1_14 (@Eq.refl.{1} Bool Bool.true)).2.2.1

theorem ec53021_2689_1_319 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2689_1_201 P r) (Nat.mul (Nat.succ (nat_lit 1966079999)) ec53021_2689_1_143) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2689_1_208 P r ec53021_2689_1_143 Bool.false (nat_lit 1966079999) (ec53021_2689_1_318 P r)

theorem ec53021_2689_1_320 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2689_1_201 P r) ec53021_2689_1_154 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2689_1_201 P r) (Nat.add ec53021_2689_1_144 ec53021_2689_1_154) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2689_1_206 P r ec53021_2689_1_144 ec53021_2689_1_154 Bool.false Bool.false (ec53021_2689_1_319 P r)

theorem ec53021_2689_1_321 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), @LE.le.{0} Real Real.instLE (ec53021_2689_1_45 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2689_1_201 P r) (Nat.add ec53021_2689_1_92 ec53021_2689_1_98) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2689_1_268 P r (ec53021_2689_1_254 P r)

theorem ec53021_2689_1_322 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2689_1_201 P r) (Nat.add ec53021_2689_1_92 ec53021_2689_1_98) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2689_1_321 P r (ec53021_2689_1_6 P).1

theorem ec53021_2689_1_323 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2689_1_201 P r) (Nat.mul (Nat.succ (nat_lit 29999)) ec53021_2689_1_140) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2689_1_208 P r ec53021_2689_1_140 Bool.false (nat_lit 29999) (ec53021_2689_1_322 P r)

theorem ec53021_2689_1_324 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), @Eq.{1} Real (ec53021_2689_1_83 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53021_2689_1_66 P) (ec53021_2689_1_11 P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2689_1_201 P r) (Nat.add ec53021_2689_1_108 ec53021_2689_1_148) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2689_1_245 P r (ec53021_2689_1_307 P r)

theorem ec53021_2689_1_325 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2689_1_201 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53021_2689_1_45 P) ec53021_2689_1_29) (Nat.add ec53021_2689_1_90 ec53021_2689_1_74) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2689_1_267 P r (ec53021_2689_1_287 P r)

theorem ec53021_2689_1_326 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), @Eq.{1} Real ec53021_2689_1_12 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec53021_2689_1_13) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2689_1_201 P r) (Nat.add ec53021_2689_1_91 ec53021_2689_1_77) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2689_1_281 P r (ec53021_2689_1_278 P r)

theorem ec53021_2689_1_327 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2689_1_201 P r) (Nat.add ec53021_2689_1_91 ec53021_2689_1_77) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2689_1_326 P r (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower Bool.false (nat_lit 15625) (nat_lit 6) (nat_lit 5) (@Eq.refl.{1} Bool Bool.true))

theorem ec53021_2689_1_328 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec53021_2689_1_47) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec53021_2689_1_13) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2689_1_201 P r) (Nat.add ec53021_2689_1_85 ec53021_2689_1_89) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2689_1_286 P r (ec53021_2689_1_274 P r)

theorem ec53021_2689_1_329 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2689_1_201 P r) (Nat.add ec53021_2689_1_85 ec53021_2689_1_89) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2689_1_328 P r (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose Bool.false (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) (@Eq.refl.{1} Bool Bool.true) (@Eq.refl.{1} Bool Bool.true)).1

theorem ec53021_2689_1_330 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2689_1_201 P r) (Nat.add ec53021_2689_1_108 ec53021_2689_1_148) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2689_1_324 P r ((ec53021_2689_1_68 P).2.2.2.2.2.2.2.2.2.2.1 (ec53021_2689_1_160 P))

theorem ec53021_2689_1_331 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2689_1_201 P r) (Nat.mul (Nat.succ (nat_lit 589823999999)) ec53021_2689_1_134) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2689_1_208 P r ec53021_2689_1_134 Bool.false (nat_lit 589823999999) (ec53021_2689_1_327 P r)

theorem ec53021_2689_1_332 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2689_1_201 P r) (Nat.mul (Nat.succ (nat_lit 13823999999)) ec53021_2689_1_138) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2689_1_208 P r ec53021_2689_1_138 Bool.false (nat_lit 13823999999) (ec53021_2689_1_329 P r)

theorem ec53021_2689_1_333 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2689_1_201 P r) (Nat.mul (Nat.succ (nat_lit 99)) ec53021_2689_1_170) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2689_1_208 P r ec53021_2689_1_170 Bool.false (nat_lit 99) (ec53021_2689_1_330 P r)

theorem ec53021_2689_1_334 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2689_1_201 P r) ec53021_2689_1_159 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2689_1_201 P r) (Nat.add ec53021_2689_1_139 ec53021_2689_1_159) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2689_1_206 P r ec53021_2689_1_139 ec53021_2689_1_159 Bool.false Bool.false (ec53021_2689_1_332 P r)

theorem ec53021_2689_1_335 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec53021_2689_1_21) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec53021_2689_1_47) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2689_1_201 P r) (Nat.add ec53021_2689_1_75 ec53021_2689_1_87) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2689_1_293 P r (ec53021_2689_1_279 P r)

theorem ec53021_2689_1_336 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2689_1_201 P r) (Nat.add ec53021_2689_1_75 ec53021_2689_1_87) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2689_1_335 P r OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.1

theorem ec53021_2689_1_337 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2689_1_201 P r) (Nat.mul (Nat.succ (nat_lit 117503999998)) ec53021_2689_1_132) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2689_1_208 P r ec53021_2689_1_132 Bool.true (nat_lit 117503999998) (ec53021_2689_1_336 P r)

theorem ec53021_2689_1_338 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2689_1_201 P r) ec53021_2689_1_141 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2689_1_201 P r) (Nat.add ec53021_2689_1_135 ec53021_2689_1_141) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2689_1_206 P r ec53021_2689_1_135 ec53021_2689_1_141 Bool.true Bool.false (ec53021_2689_1_337 P r)

theorem ec53021_2689_1_340 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2689_1_201 P r) (Nat.add ec53021_2689_1_176 ec53021_2689_1_84) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2689_1_308 P r (ec53021_2689_1_294 P r)

theorem ec53021_2689_1_341 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2689_1_201 P r) ec53021_2689_1_173 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2689_1_201 P r) (Nat.add ec53021_2689_1_181 ec53021_2689_1_173) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2689_1_206 P r ec53021_2689_1_181 ec53021_2689_1_173 Bool.true Bool.true (ec53021_2689_1_340 P r)

theorem ec53021_2689_1_342 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec53021_2689_1_49 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53021_2689_1_45 P) ec53021_2689_1_29) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2689_1_201 P r) (Nat.add ec53021_2689_1_104 ec53021_2689_1_133) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2689_1_262 P r (ec53021_2689_1_325 P r)

theorem ec53021_2689_1_343 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2689_1_201 P r) (Nat.add ec53021_2689_1_104 ec53021_2689_1_133) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2689_1_342 P r ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec53021_2689_1_45 P)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules (ec53021_2689_1_3 P) ec53021_2689_1_14 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven (nat_lit 150))).1)

theorem ec53021_2689_1_344 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2689_1_201 P r) (Nat.mul (Nat.succ (nat_lit 29999)) ec53021_2689_1_166) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2689_1_208 P r ec53021_2689_1_166 Bool.true (nat_lit 29999) (ec53021_2689_1_343 P r)

theorem ec53021_2689_1_345 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2689_1_201 P r) (Nat.add ec53021_2689_1_144 ec53021_2689_1_154) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2689_1_320 P r (ec53021_2689_1_304 P r)

theorem ec53021_2689_1_346 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2689_1_201 P r) ec53021_2689_1_153 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2689_1_201 P r) (Nat.add ec53021_2689_1_168 ec53021_2689_1_153) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2689_1_206 P r ec53021_2689_1_168 ec53021_2689_1_153 Bool.true Bool.false (ec53021_2689_1_344 P r)

theorem ec53021_2689_1_347 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2689_1_201 P r) ec53021_2689_1_192 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2689_1_201 P r) (Nat.add ec53021_2689_1_180 ec53021_2689_1_192) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2689_1_206 P r ec53021_2689_1_180 ec53021_2689_1_192 Bool.false Bool.false (ec53021_2689_1_345 P r)

theorem ec53021_2689_1_348 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2689_1_201 P r) (Nat.add ec53021_2689_1_139 ec53021_2689_1_159) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2689_1_334 P r (ec53021_2689_1_283 P r)

theorem ec53021_2689_1_349 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2689_1_201 P r) (Nat.add ec53021_2689_1_152 ec53021_2689_1_136) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2689_1_302 P r (ec53021_2689_1_331 P r)

theorem ec53021_2689_1_350 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2689_1_201 P r) ec53021_2689_1_179 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2689_1_201 P r) (Nat.add ec53021_2689_1_177 ec53021_2689_1_179) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2689_1_206 P r ec53021_2689_1_177 ec53021_2689_1_179 Bool.false Bool.false (ec53021_2689_1_349 P r)

theorem ec53021_2689_1_352 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2689_1_201 P r) (Nat.add ec53021_2689_1_135 ec53021_2689_1_141) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2689_1_338 P r (ec53021_2689_1_323 P r)

theorem ec53021_2689_1_353 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2689_1_201 P r) (Nat.add ec53021_2689_1_168 ec53021_2689_1_153) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2689_1_346 P r (ec53021_2689_1_309 P r)

theorem ec53021_2689_1_354 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2689_1_201 P r) ec53021_2689_1_191 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2689_1_201 P r) (Nat.add ec53021_2689_1_182 ec53021_2689_1_191) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2689_1_206 P r ec53021_2689_1_182 ec53021_2689_1_191 Bool.true Bool.true (ec53021_2689_1_353 P r)

theorem ec53021_2689_1_355 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2689_1_201 P r) (Nat.add ec53021_2689_1_177 ec53021_2689_1_179) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2689_1_350 P r (ec53021_2689_1_348 P r)

theorem ec53021_2689_1_356 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2689_1_201 P r) (Nat.add ec53021_2689_1_181 ec53021_2689_1_173) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2689_1_341 P r (ec53021_2689_1_352 P r)

theorem ec53021_2689_1_357 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2689_1_201 P r) ec53021_2689_1_213 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2689_1_201 P r) (Nat.add ec53021_2689_1_190 ec53021_2689_1_213) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2689_1_206 P r ec53021_2689_1_190 ec53021_2689_1_213 Bool.false Bool.true (ec53021_2689_1_355 P r)

theorem ec53021_2689_1_358 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2689_1_201 P r) ec53021_2689_1_198 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2689_1_201 P r) (Nat.add ec53021_2689_1_189 ec53021_2689_1_198) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2689_1_206 P r ec53021_2689_1_189 ec53021_2689_1_198 Bool.true Bool.false (ec53021_2689_1_356 P r)

theorem ec53021_2797_1_0 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), @LE.le.{0} Real Real.instLE (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (OAI.NumberTheory.ABC.Scale.S (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P)) (@OfNat.ofNat.{0} Nat (nat_lit 214) (instOfNatNat (nat_lit 214)))) (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.hub P r) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.hub_lo P r

theorem ec53021_2797_1_6 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) (@OfNat.ofNat.{0} Nat (nat_lit 10) (instOfNatNat (nat_lit 10)))) (OAI.NumberTheory.ABC.Scale.S (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.ABC.Scale.hS (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P)

theorem ec53021_2797_1_19 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (n : Nat), @Eq.{1} Bool (Nat.ble (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec53021_2797_1_8 P) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec53021_2797_1_8 P) n)) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec53021_2797_1_8 P) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec53021_2797_1_8 P) n)) (And (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec53021_2797_1_8 P) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53021_2797_1_8 P)))) (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec53021_2797_1_8 P) → @LE.le.{0} Real Real.instLE (ec53021_2797_1_8 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec53021_2797_1_8 P) n) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.true (ec53021_2797_1_8 P)

@[reducible] noncomputable def ec53021_2797_1_21 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_2797_1_16

@[reducible] noncomputable def ec53021_2797_1_24 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_2797_1_16

@[reducible] noncomputable def ec53021_2797_1_26 :
    Nat :=
  ec53021_2797_1_24 (nat_lit 1)

@[reducible] noncomputable def ec53021_2797_1_27 :
    Nat :=
  ec53021_2797_1_21 (nat_lit 1)

@[reducible] noncomputable def ec53021_2797_1_28 :
    Nat :=
  Nat.add (nat_lit 0) ec53021_2797_1_26

@[reducible] noncomputable def ec53021_2797_1_29 :
    Nat :=
  ec53021_2797_1_24 ec53021_2797_1_4

@[reducible] noncomputable def ec53021_2797_1_30 :
    Nat :=
  Nat.mul (nat_lit 10000000000) ec53021_2797_1_27

@[reducible] noncomputable def ec53021_2797_1_36 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 9999999999)) ec53021_2797_1_28

theorem ec53021_2797_1_38 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec53021_2797_1_8 P) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec53021_2797_1_8 P) ec53021_2797_1_13)) (And (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec53021_2797_1_8 P) ec53021_2797_1_13)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec53021_2797_1_13 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53021_2797_1_8 P)))) (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec53021_2797_1_8 P) → @LE.le.{0} Real Real.instLE (ec53021_2797_1_8 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec53021_2797_1_8 P) ec53021_2797_1_13) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (ec53021_2797_1_19 P ec53021_2797_1_13 (@Eq.refl.{1} Bool Bool.true)).2

@[reducible] noncomputable def ec53021_2797_1_42 :
    Nat :=
  Nat.add ec53021_2797_1_30 ec53021_2797_1_29

@[reducible] noncomputable def ec53021_2797_1_54 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_2797_1_53

@[reducible] noncomputable def ec53021_2797_1_55 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_2797_1_53

@[reducible] noncomputable def ec53021_2797_1_56 :
    Nat :=
  ec53021_2797_1_55 (nat_lit 1)

@[reducible] noncomputable def ec53021_2797_1_57 :
    Nat :=
  ec53021_2797_1_54 (nat_lit 1)

@[reducible] noncomputable def ec53021_2797_1_59 :
    Nat :=
  ec53021_2797_1_54 ec53021_2797_1_7

@[reducible] noncomputable def ec53021_2797_1_60 :
    Nat :=
  ec53021_2797_1_55 ec53021_2797_1_7

@[reducible] noncomputable def ec53021_2797_1_62 :
    Nat :=
  ec53021_2797_1_55 ec53021_2797_1_18

@[reducible] noncomputable def ec53021_2797_1_63 :
    Nat :=
  ec53021_2797_1_54 ec53021_2797_1_18

@[reducible] noncomputable def ec53021_2797_1_64 :
    Nat :=
  Nat.add (nat_lit 0) ec53021_2797_1_60

@[reducible] noncomputable def ec53021_2797_1_65 :
    Nat :=
  ec53021_2797_1_54 ec53021_2797_1_25

@[reducible] noncomputable def ec53021_2797_1_66 :
    Nat :=
  ec53021_2797_1_55 ec53021_2797_1_25

@[reducible] noncomputable def ec53021_2797_1_67 :
    Nat :=
  Nat.mul (nat_lit 10) ec53021_2797_1_63

@[reducible] noncomputable def ec53021_2797_1_68 :
    Nat :=
  ec53021_2797_1_3 ec53021_2797_1_64

@[reducible] noncomputable def ec53021_2797_1_69 :
    Nat :=
  ec53021_2797_1_54 ec53021_2797_1_31

@[reducible] noncomputable def ec53021_2797_1_70 :
    Nat :=
  ec53021_2797_1_55 ec53021_2797_1_31

@[reducible] noncomputable def ec53021_2797_1_72 :
    Nat :=
  Nat.mul (nat_lit 256) ec53021_2797_1_70

@[reducible] noncomputable def ec53021_2797_1_74 :
    Nat :=
  Nat.mul (nat_lit 10) ec53021_2797_1_69

@[reducible] noncomputable def ec53021_2797_1_75 :
    Nat :=
  ec53021_2797_1_54 ec53021_2797_1_33

@[reducible] noncomputable def ec53021_2797_1_76 :
    Nat :=
  ec53021_2797_1_55 ec53021_2797_1_33

@[reducible] noncomputable def ec53021_2797_1_78 :
    Nat :=
  Nat.mul (nat_lit 594) ec53021_2797_1_75

@[reducible] noncomputable def ec53021_2797_1_79 :
    Nat :=
  ec53021_2797_1_54 ec53021_2797_1_37

@[reducible] noncomputable def ec53021_2797_1_81 :
    Nat :=
  ec53021_2797_1_55 ec53021_2797_1_37

@[reducible] noncomputable def ec53021_2797_1_82 :
    Nat :=
  ec53021_2797_1_55 ec53021_2797_1_40

@[reducible] noncomputable def ec53021_2797_1_83 :
    Nat :=
  ec53021_2797_1_54 ec53021_2797_1_40

@[reducible] noncomputable def ec53021_2797_1_84 :
    Nat :=
  ec53021_2797_1_55 ec53021_2797_1_41

@[reducible] noncomputable def ec53021_2797_1_85 :
    Nat :=
  ec53021_2797_1_54 ec53021_2797_1_41

@[reducible] noncomputable def ec53021_2797_1_86 :
    Nat :=
  Nat.mul (nat_lit 8) ec53021_2797_1_82

@[reducible] noncomputable def ec53021_2797_1_87 :
    Nat :=
  Nat.mul (nat_lit 214) ec53021_2797_1_83

@[reducible] noncomputable def ec53021_2797_1_89 :
    Nat :=
  ec53021_2797_1_55 ec53021_2797_1_43

@[reducible] noncomputable def ec53021_2797_1_90 :
    Nat :=
  ec53021_2797_1_54 ec53021_2797_1_43

@[reducible] noncomputable def ec53021_2797_1_91 :
    Nat :=
  Nat.mul (nat_lit 8) ec53021_2797_1_89

@[reducible] noncomputable def ec53021_2797_1_92 :
    Nat :=
  ec53021_2797_1_55 ec53021_2797_1_49

@[reducible] noncomputable def ec53021_2797_1_93 :
    Nat :=
  ec53021_2797_1_54 ec53021_2797_1_49

@[reducible] noncomputable def ec53021_2797_1_94 :
    Nat :=
  ec53021_2797_1_55 ec53021_2797_1_52

@[reducible] noncomputable def ec53021_2797_1_95 :
    Nat :=
  ec53021_2797_1_54 ec53021_2797_1_52

theorem ec53021_2797_1_98 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec53021_2797_1_16 ec53021_2797_1_96 ec53021_2797_1_16 ec53021_2797_1_96 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 40000000004) ec53021_2797_1_16 ec53021_2797_1_96

theorem ec53021_2797_1_99 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec53021_2797_1_16 ec53021_2797_1_96 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec53021_2797_1_16 ec53021_2797_1_96) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_2797_1_16 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 40000000004) ec53021_2797_1_16 ec53021_2797_1_96

theorem ec53021_2797_1_100 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec53021_2797_1_16 ec53021_2797_1_96 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec53021_2797_1_16 ec53021_2797_1_96) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_2797_1_16 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 40000000004) ec53021_2797_1_16 ec53021_2797_1_96

@[reducible] noncomputable def ec53021_2797_1_102 :
    Nat :=
  Nat.add ec53021_2797_1_67 ec53021_2797_1_65

@[reducible] noncomputable def ec53021_2797_1_103 :
    Nat :=
  Nat.add ec53021_2797_1_59 ec53021_2797_1_76

@[reducible] noncomputable def ec53021_2797_1_104 :
    Nat :=
  Nat.add ec53021_2797_1_75 ec53021_2797_1_62

@[reducible] noncomputable def ec53021_2797_1_105 :
    Nat :=
  ec53021_2797_1_3 ec53021_2797_1_103

@[reducible] noncomputable def ec53021_2797_1_106 :
    Nat :=
  Nat.add ec53021_2797_1_74 ec53021_2797_1_66

@[reducible] noncomputable def ec53021_2797_1_107 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 95999)) ec53021_2797_1_104

@[reducible] noncomputable def ec53021_2797_1_108 :
    Nat :=
  ec53021_2797_1_5 ec53021_2797_1_106

@[reducible] noncomputable def ec53021_2797_1_109 :
    Nat :=
  Nat.add ec53021_2797_1_57 ec53021_2797_1_92

@[reducible] noncomputable def ec53021_2797_1_110 :
    Nat :=
  Nat.add ec53021_2797_1_78 ec53021_2797_1_72

@[reducible] noncomputable def ec53021_2797_1_111 :
    Nat :=
  ec53021_2797_1_5 ec53021_2797_1_109

@[reducible] noncomputable def ec53021_2797_1_112 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 374)) ec53021_2797_1_110

@[reducible] noncomputable def ec53021_2797_1_113 :
    Nat :=
  Nat.add ec53021_2797_1_87 ec53021_2797_1_81

@[reducible] noncomputable def ec53021_2797_1_114 :
    Nat :=
  ec53021_2797_1_2 ec53021_2797_1_113

@[reducible] noncomputable def ec53021_2797_1_115 :
    Nat :=
  Nat.add ec53021_2797_1_79 ec53021_2797_1_94

@[reducible] noncomputable def ec53021_2797_1_116 :
    Nat :=
  Nat.add ec53021_2797_1_93 ec53021_2797_1_82

@[reducible] noncomputable def ec53021_2797_1_117 :
    Nat :=
  Nat.add ec53021_2797_1_90 ec53021_2797_1_86

@[reducible] noncomputable def ec53021_2797_1_118 :
    Nat :=
  Nat.add ec53021_2797_1_85 ec53021_2797_1_91

@[reducible] noncomputable def ec53021_2797_1_119 :
    Nat :=
  ec53021_2797_1_5 ec53021_2797_1_116

@[reducible] noncomputable def ec53021_2797_1_120 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 511)) ec53021_2797_1_117

@[reducible] noncomputable def ec53021_2797_1_121 :
    Nat :=
  ec53021_2797_1_2 ec53021_2797_1_115

@[reducible] noncomputable def ec53021_2797_1_122 :
    Nat :=
  Nat.add ec53021_2797_1_95 ec53021_2797_1_84

@[reducible] noncomputable def ec53021_2797_1_124 :
    Nat :=
  ec53021_2797_1_2 ec53021_2797_1_118

@[reducible] noncomputable def ec53021_2797_1_125 :
    Nat :=
  Nat.add ec53021_2797_1_102 ec53021_2797_1_56

@[reducible] noncomputable def ec53021_2797_1_126 :
    Nat :=
  ec53021_2797_1_2 ec53021_2797_1_122

@[reducible] noncomputable def ec53021_2797_1_127 :
    Nat :=
  ec53021_2797_1_5 ec53021_2797_1_125

@[reducible] noncomputable def ec53021_2797_1_128 :
    Nat :=
  Nat.add ec53021_2797_1_68 ec53021_2797_1_105

@[reducible] noncomputable def ec53021_2797_1_131 :
    Nat :=
  Nat.add ec53021_2797_1_108 ec53021_2797_1_112

theorem ec53021_2797_1_132 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec53021_2797_1_16 ec53021_2797_1_96 ec53021_2797_1_4 ec53021_2797_1_34 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 40000000004) ec53021_2797_1_16 ec53021_2797_1_96 ec53021_2797_1_4 ec53021_2797_1_71 ec53021_2797_1_34 ec53021_2797_1_98

@[reducible] noncomputable def ec53021_2797_1_133 :
    Nat :=
  Nat.add ec53021_2797_1_127 ec53021_2797_1_107

@[reducible] noncomputable def ec53021_2797_1_134 :
    Nat :=
  Nat.add ec53021_2797_1_119 ec53021_2797_1_121

@[reducible] noncomputable def ec53021_2797_1_135 :
    Nat :=
  Nat.add ec53021_2797_1_124 ec53021_2797_1_120

@[reducible] noncomputable def ec53021_2797_1_136 :
    Nat :=
  Nat.add ec53021_2797_1_126 ec53021_2797_1_128

@[reducible] noncomputable def ec53021_2797_1_138 :
    Nat :=
  Nat.add ec53021_2797_1_111 ec53021_2797_1_133

@[reducible] noncomputable def ec53021_2797_1_140 :
    Nat :=
  Nat.add ec53021_2797_1_114 ec53021_2797_1_135

@[reducible] noncomputable def ec53021_2797_1_142 :
    Nat :=
  Nat.add ec53021_2797_1_131 ec53021_2797_1_134

theorem ec53021_2797_1_144 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3490800) ec53021_2797_1_53 (ec53021_2797_1_143 P r) ec53021_2797_1_53 (ec53021_2797_1_143 P r) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 3490800) ec53021_2797_1_53 (ec53021_2797_1_143 P r)

theorem ec53021_2797_1_145 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3490800) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3490800) ec53021_2797_1_53 (ec53021_2797_1_143 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3490800) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3490800) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3490800) ec53021_2797_1_53 (ec53021_2797_1_143 P r) d t :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 3490800) ec53021_2797_1_53 (ec53021_2797_1_143 P r)

theorem ec53021_2797_1_147 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3490800) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3490800) ec53021_2797_1_53 (ec53021_2797_1_143 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3490800) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3490800) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3490800) ec53021_2797_1_53 (ec53021_2797_1_143 P r)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_2797_1_53 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 3490800) ec53021_2797_1_53 (ec53021_2797_1_143 P r)

theorem ec53021_2797_1_148 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3490800) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3490800) ec53021_2797_1_53 (ec53021_2797_1_143 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3490800) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3490800) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3490800) ec53021_2797_1_53 (ec53021_2797_1_143 P r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_2797_1_53 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 3490800) ec53021_2797_1_53 (ec53021_2797_1_143 P r)

theorem ec53021_2797_1_149 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2797_1_146 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2797_1_146 P r) y l → @Eq.{1} Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2797_1_146 P r) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec53021_2797_1_146 P r)

theorem ec53021_2797_1_150 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2797_1_146 P r) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2797_1_146 P r) (Nat.mul (Nat.succ n) k) s :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec53021_2797_1_146 P r)

theorem ec53021_2797_1_151 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2797_1_146 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2797_1_146 P r) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2797_1_146 P r) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec53021_2797_1_146 P r)

theorem ec53021_2797_1_152 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2797_1_146 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2797_1_146 P r) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2797_1_146 P r) (Nat.add k l) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec53021_2797_1_146 P r)

theorem ec53021_2797_1_153 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2797_1_146 P r) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2797_1_146 P r) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2797_1_146 P r) (Nat.add k l) (Bool.or s t) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec53021_2797_1_146 P r)

theorem ec53021_2797_1_154 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2797_1_146 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2797_1_146 P r) y l → @Eq.{1} Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2797_1_146 P r) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec53021_2797_1_146 P r)

theorem ec53021_2797_1_155 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2797_1_146 P r) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2797_1_146 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec53021_2797_1_146 P r)

theorem ec53021_2797_1_156 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2797_1_146 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2797_1_146 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec53021_2797_1_146 P r)

@[reducible] noncomputable def ec53021_2797_1_157 :
    Nat :=
  Nat.add ec53021_2797_1_136 ec53021_2797_1_140

@[reducible] noncomputable def ec53021_2797_1_158 :
    Nat :=
  Nat.add ec53021_2797_1_138 ec53021_2797_1_142

theorem ec53021_2797_1_159 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3490800) ec53021_2797_1_53 (ec53021_2797_1_143 P r) ec53021_2797_1_52 (ec53021_2797_1_141 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2797_1_145 P r ec53021_2797_1_52 (ec53021_2797_1_15 P r) (ec53021_2797_1_141 P) (ec53021_2797_1_144 P r)

theorem ec53021_2797_1_160 :
    @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53021_2797_1_71 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 40000000004) ec53021_2797_1_16 ec53021_2797_1_96 (Nat.add ec53021_2797_1_36 ec53021_2797_1_42) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53021_2797_1_71 (nat_lit 0) (ec53021_2797_1_21 ec53021_2797_1_4) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec53021_2797_1_97) (ec53021_2797_1_99 ec53021_2797_1_4 ec53021_2797_1_71 ec53021_2797_1_34 ec53021_2797_1_98) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec53021_2797_1_97 ec53021_2797_1_36 ec53021_2797_1_42 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec53021_2797_1_97 ec53021_2797_1_28 Bool.true (nat_lit 9999999999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec53021_2797_1_97 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53021_2797_1_22 (nat_lit 0) ec53021_2797_1_26 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec53021_2797_1_97) (ec53021_2797_1_100 (nat_lit 1) ec53021_2797_1_22 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004)) ec53021_2797_1_132) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec53021_2797_1_97 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000000000) ec53021_2797_1_22) ec53021_2797_1_71 ec53021_2797_1_30 ec53021_2797_1_29 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec53021_2797_1_97 ec53021_2797_1_22 ec53021_2797_1_27 (nat_lit 10000000000) (ec53021_2797_1_99 (nat_lit 1) ec53021_2797_1_22 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004)) ec53021_2797_1_132)) (ec53021_2797_1_100 ec53021_2797_1_4 ec53021_2797_1_71 ec53021_2797_1_34 ec53021_2797_1_98) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec53021_2797_1_71 ec53021_2797_1_22 Bool.false (nat_lit 10000000000) (nat_lit 0) ec53021_2797_1_58)))

theorem ec53021_2797_1_161 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec53021_2797_1_8 P) ec53021_2797_1_13) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (ec53021_2797_1_38 P).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53021_2797_1_71 (ec53021_2797_1_8 P) ec53021_2797_1_160 (ec53021_2797_1_6 P))

theorem ec53021_2797_1_162 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3490800) ec53021_2797_1_53 (ec53021_2797_1_143 P r) ec53021_2797_1_49 (ec53021_2797_1_139 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2797_1_145 P r ec53021_2797_1_49 ec53021_2797_1_77 (ec53021_2797_1_139 P) (ec53021_2797_1_159 P r)

theorem ec53021_2797_1_163 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3490800) ec53021_2797_1_53 (ec53021_2797_1_143 P r) ec53021_2797_1_43 (ec53021_2797_1_137 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2797_1_145 P r ec53021_2797_1_43 (ec53021_2797_1_50 P) (ec53021_2797_1_137 P) (ec53021_2797_1_162 P r)

theorem ec53021_2797_1_164 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3490800) ec53021_2797_1_53 (ec53021_2797_1_143 P r) ec53021_2797_1_41 (ec53021_2797_1_130 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2797_1_145 P r ec53021_2797_1_41 (ec53021_2797_1_80 P) (ec53021_2797_1_130 P) (ec53021_2797_1_163 P r)

theorem ec53021_2797_1_165 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3490800) ec53021_2797_1_53 (ec53021_2797_1_143 P r)) (ec53021_2797_1_20 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_2797_1_53 ec53021_2797_1_40) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2797_1_147 P r ec53021_2797_1_40 (ec53021_2797_1_20 P) (ec53021_2797_1_129 P) (ec53021_2797_1_164 P r)

theorem ec53021_2797_1_166 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3490800) ec53021_2797_1_53 (ec53021_2797_1_143 P r) ec53021_2797_1_40 (ec53021_2797_1_129 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2797_1_145 P r ec53021_2797_1_40 (ec53021_2797_1_20 P) (ec53021_2797_1_129 P) (ec53021_2797_1_164 P r)

theorem ec53021_2797_1_167 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3490800) ec53021_2797_1_53 (ec53021_2797_1_143 P r) ec53021_2797_1_37 ec53021_2797_1_123 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2797_1_145 P r ec53021_2797_1_37 (ec53021_2797_1_51 P) ec53021_2797_1_123 (ec53021_2797_1_166 P r)

theorem ec53021_2797_1_168 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3490800) ec53021_2797_1_53 (ec53021_2797_1_143 P r) ec53021_2797_1_33 ec53021_2797_1_101 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2797_1_145 P r ec53021_2797_1_33 ec53021_2797_1_48 ec53021_2797_1_101 (ec53021_2797_1_167 P r)

theorem ec53021_2797_1_169 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3490800) ec53021_2797_1_53 (ec53021_2797_1_143 P r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec53021_2797_1_48) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_2797_1_53 ec53021_2797_1_33) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2797_1_148 P r ec53021_2797_1_33 ec53021_2797_1_48 ec53021_2797_1_101 (ec53021_2797_1_167 P r)

theorem ec53021_2797_1_170 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3490800) ec53021_2797_1_53 (ec53021_2797_1_143 P r) ec53021_2797_1_31 ec53021_2797_1_88 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2797_1_145 P r ec53021_2797_1_31 ec53021_2797_1_12 ec53021_2797_1_88 (ec53021_2797_1_168 P r)

theorem ec53021_2797_1_171 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3490800) ec53021_2797_1_53 (ec53021_2797_1_143 P r) ec53021_2797_1_25 ec53021_2797_1_61 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2797_1_145 P r ec53021_2797_1_25 ec53021_2797_1_10 ec53021_2797_1_61 (ec53021_2797_1_170 P r)

theorem ec53021_2797_1_172 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3490800) ec53021_2797_1_53 (ec53021_2797_1_143 P r) ec53021_2797_1_18 ec53021_2797_1_46 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2797_1_145 P r ec53021_2797_1_18 ec53021_2797_1_9 ec53021_2797_1_46 (ec53021_2797_1_171 P r)

theorem ec53021_2797_1_173 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3490800) ec53021_2797_1_53 (ec53021_2797_1_143 P r) ec53021_2797_1_7 ec53021_2797_1_32 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2797_1_145 P r ec53021_2797_1_7 ec53021_2797_1_22 ec53021_2797_1_32 (ec53021_2797_1_172 P r)

theorem ec53021_2797_1_174 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), @Eq.{1} Real ec53021_2797_1_9 ec53021_2797_1_48 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2797_1_146 P r) (Nat.add ec53021_2797_1_75 ec53021_2797_1_62) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2797_1_154 P r ec53021_2797_1_48 ec53021_2797_1_9 ec53021_2797_1_75 ec53021_2797_1_62 (ec53021_2797_1_169 P r) (ec53021_2797_1_147 P r ec53021_2797_1_18 ec53021_2797_1_9 ec53021_2797_1_46 (ec53021_2797_1_171 P r))

theorem ec53021_2797_1_175 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2797_1_146 P r) (Nat.add ec53021_2797_1_75 ec53021_2797_1_62) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2797_1_174 P r (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.true)

theorem ec53021_2797_1_176 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec53021_2797_1_48) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec53021_2797_1_12) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2797_1_146 P r) (Nat.add ec53021_2797_1_78 ec53021_2797_1_72) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2797_1_151 P r (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec53021_2797_1_48) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec53021_2797_1_12) ec53021_2797_1_78 ec53021_2797_1_72 (ec53021_2797_1_156 P r ec53021_2797_1_48 ec53021_2797_1_75 (nat_lit 594) (ec53021_2797_1_169 P r)) (ec53021_2797_1_155 P r ec53021_2797_1_12 ec53021_2797_1_70 (nat_lit 256) (ec53021_2797_1_147 P r ec53021_2797_1_31 ec53021_2797_1_12 ec53021_2797_1_88 (ec53021_2797_1_168 P r)))

theorem ec53021_2797_1_177 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2797_1_146 P r) (Nat.add ec53021_2797_1_78 ec53021_2797_1_72) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2797_1_176 P r (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose Bool.true (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) (@Eq.refl.{1} Bool Bool.true) (@Eq.refl.{1} Bool Bool.true)).1

theorem ec53021_2797_1_178 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), @Eq.{1} Real ec53021_2797_1_48 ec53021_2797_1_22 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2797_1_146 P r) (Nat.add ec53021_2797_1_59 ec53021_2797_1_76) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2797_1_154 P r ec53021_2797_1_22 ec53021_2797_1_48 ec53021_2797_1_59 ec53021_2797_1_76 (ec53021_2797_1_148 P r ec53021_2797_1_7 ec53021_2797_1_22 ec53021_2797_1_32 (ec53021_2797_1_172 P r)) (ec53021_2797_1_147 P r ec53021_2797_1_33 ec53021_2797_1_48 ec53021_2797_1_101 (ec53021_2797_1_167 P r))

theorem ec53021_2797_1_179 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2797_1_146 P r) (Nat.add ec53021_2797_1_59 ec53021_2797_1_76) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2797_1_178 P r (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec53021_2797_1_48 ec53021_2797_1_22 Bool.false (nat_lit 1) (nat_lit 0) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.logTwo)

theorem ec53021_2797_1_180 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), @Eq.{1} Real ec53021_2797_1_10 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec53021_2797_1_12) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2797_1_146 P r) (Nat.add ec53021_2797_1_74 ec53021_2797_1_66) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2797_1_154 P r (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec53021_2797_1_12) ec53021_2797_1_10 ec53021_2797_1_74 ec53021_2797_1_66 (ec53021_2797_1_156 P r ec53021_2797_1_12 ec53021_2797_1_69 (nat_lit 10) (ec53021_2797_1_148 P r ec53021_2797_1_31 ec53021_2797_1_12 ec53021_2797_1_88 (ec53021_2797_1_168 P r))) (ec53021_2797_1_147 P r ec53021_2797_1_25 ec53021_2797_1_10 ec53021_2797_1_61 (ec53021_2797_1_170 P r))

theorem ec53021_2797_1_181 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2797_1_146 P r) (Nat.add ec53021_2797_1_74 ec53021_2797_1_66) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2797_1_180 P r (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower Bool.true (nat_lit 9765625) (nat_lit 10) (nat_lit 5) (@Eq.refl.{1} Bool Bool.true))

theorem ec53021_2797_1_182 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2797_1_146 P r) (Nat.mul (Nat.succ (nat_lit 95999)) ec53021_2797_1_104) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2797_1_150 P r ec53021_2797_1_104 Bool.false (nat_lit 95999) (ec53021_2797_1_175 P r)

theorem ec53021_2797_1_183 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2797_1_146 P r) (Nat.mul (Nat.succ (nat_lit 374)) ec53021_2797_1_110) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2797_1_150 P r ec53021_2797_1_110 Bool.false (nat_lit 374) (ec53021_2797_1_177 P r)

theorem ec53021_2797_1_184 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2797_1_146 P r) (Nat.mul (Nat.succ (nat_lit 318749)) ec53021_2797_1_103) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2797_1_150 P r ec53021_2797_1_103 Bool.false (nat_lit 318749) (ec53021_2797_1_179 P r)

theorem ec53021_2797_1_185 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2797_1_146 P r) (Nat.mul (Nat.succ (nat_lit 9599)) ec53021_2797_1_106) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2797_1_150 P r ec53021_2797_1_106 Bool.false (nat_lit 9599) (ec53021_2797_1_181 P r)

theorem ec53021_2797_1_186 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2797_1_146 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec53021_2797_1_23 ec53021_2797_1_10)) (Nat.add ec53021_2797_1_67 ec53021_2797_1_65) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec53021_2797_1_146 P r) ec53021_2797_1_23 ec53021_2797_1_10 ec53021_2797_1_67 ec53021_2797_1_65 (ec53021_2797_1_156 P r ec53021_2797_1_9 ec53021_2797_1_63 (nat_lit 10) (ec53021_2797_1_148 P r ec53021_2797_1_18 ec53021_2797_1_9 ec53021_2797_1_46 (ec53021_2797_1_171 P r))) (ec53021_2797_1_148 P r ec53021_2797_1_25 ec53021_2797_1_10 ec53021_2797_1_61 (ec53021_2797_1_170 P r))

theorem ec53021_2797_1_187 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2797_1_146 P r) ec53021_2797_1_112 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2797_1_146 P r) (Nat.add ec53021_2797_1_108 ec53021_2797_1_112) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2797_1_153 P r ec53021_2797_1_108 ec53021_2797_1_112 Bool.false Bool.false (ec53021_2797_1_185 P r)

theorem ec53021_2797_1_188 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2797_1_146 P r) ec53021_2797_1_11 ec53021_2797_1_56 → @Eq.{1} Real ec53021_2797_1_11 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec53021_2797_1_23 ec53021_2797_1_10) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2797_1_146 P r) (Nat.add ec53021_2797_1_102 ec53021_2797_1_56) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2797_1_154 P r (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec53021_2797_1_23 ec53021_2797_1_10) ec53021_2797_1_11 ec53021_2797_1_102 ec53021_2797_1_56 (ec53021_2797_1_186 P r)

theorem ec53021_2797_1_189 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2797_1_146 P r) (Nat.add ec53021_2797_1_124 ec53021_2797_1_120) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2797_1_153 P r ec53021_2797_1_124 ec53021_2797_1_120 Bool.false Bool.false (ec53021_2797_1_150 P r ec53021_2797_1_118 Bool.false (nat_lit 63) (ec53021_2797_1_149 P r (ec53021_2797_1_80 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 8) (ec53021_2797_1_50 P)) ec53021_2797_1_85 ec53021_2797_1_91 (ec53021_2797_1_148 P r ec53021_2797_1_41 (ec53021_2797_1_80 P) (ec53021_2797_1_130 P) (ec53021_2797_1_163 P r)) (ec53021_2797_1_155 P r (ec53021_2797_1_50 P) ec53021_2797_1_89 (nat_lit 8) (ec53021_2797_1_147 P r ec53021_2797_1_43 (ec53021_2797_1_50 P) (ec53021_2797_1_137 P) (ec53021_2797_1_162 P r))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.true (ec53021_2797_1_47 P) ec53021_2797_1_14 (@Eq.refl.{1} Bool Bool.true)).2.2.1)) (ec53021_2797_1_150 P r ec53021_2797_1_117 Bool.false (nat_lit 511) (ec53021_2797_1_149 P r (ec53021_2797_1_50 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 8) (ec53021_2797_1_20 P)) ec53021_2797_1_90 ec53021_2797_1_86 (ec53021_2797_1_148 P r ec53021_2797_1_43 (ec53021_2797_1_50 P) (ec53021_2797_1_137 P) (ec53021_2797_1_162 P r)) (ec53021_2797_1_155 P r (ec53021_2797_1_20 P) ec53021_2797_1_82 (nat_lit 8) (ec53021_2797_1_165 P r)) (ec53021_2797_1_19 P ec53021_2797_1_14 (@Eq.refl.{1} Bool Bool.true)).2.2.1))

theorem ec53021_2797_1_190 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2797_1_146 P r) (Nat.add ec53021_2797_1_119 ec53021_2797_1_121) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2797_1_153 P r ec53021_2797_1_119 ec53021_2797_1_121 Bool.false Bool.false (ec53021_2797_1_150 P r ec53021_2797_1_116 Bool.false (nat_lit 9599) (ec53021_2797_1_151 P r ec53021_2797_1_77 (ec53021_2797_1_20 P) ec53021_2797_1_93 ec53021_2797_1_82 (ec53021_2797_1_148 P r ec53021_2797_1_49 ec53021_2797_1_77 (ec53021_2797_1_139 P) (ec53021_2797_1_159 P r)) (ec53021_2797_1_165 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.true ec53021_2797_1_71 (ec53021_2797_1_8 P) (ec53021_2797_1_6 P) ec53021_2797_1_160))) (ec53021_2797_1_150 P r ec53021_2797_1_115 Bool.false (nat_lit 63) (ec53021_2797_1_151 P r (ec53021_2797_1_51 P) (ec53021_2797_1_15 P r) ec53021_2797_1_79 ec53021_2797_1_94 (ec53021_2797_1_148 P r ec53021_2797_1_37 (ec53021_2797_1_51 P) ec53021_2797_1_123 (ec53021_2797_1_166 P r)) (ec53021_2797_1_147 P r ec53021_2797_1_52 (ec53021_2797_1_15 P r) (ec53021_2797_1_141 P) (ec53021_2797_1_144 P r)) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.true (ec53021_2797_1_45 P) (ec53021_2797_1_1 P r) (ec53021_2797_1_0 P r) (ec53021_2797_1_161 P))))

theorem ec53021_2797_1_191 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), @Eq.{1} Real ec53021_2797_1_11 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec53021_2797_1_23 ec53021_2797_1_10) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2797_1_146 P r) (Nat.add ec53021_2797_1_102 ec53021_2797_1_56) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2797_1_188 P r (ec53021_2797_1_147 P r (nat_lit 1) ec53021_2797_1_11 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3490800)) (ec53021_2797_1_173 P r))

theorem ec53021_2797_1_192 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2797_1_146 P r) (Nat.add ec53021_2797_1_102 ec53021_2797_1_56) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2797_1_191 P r (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.true (nat_lit 10000000000) (nat_lit 10) (nat_lit 2) (nat_lit 9765625) (@Eq.refl.{1} Bool Bool.true) (@Eq.refl.{1} Bool Bool.true))

theorem ec53021_2797_1_193 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2797_1_146 P r) (Nat.add ec53021_2797_1_68 ec53021_2797_1_105) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2797_1_153 P r ec53021_2797_1_68 ec53021_2797_1_105 Bool.true Bool.false (ec53021_2797_1_150 P r ec53021_2797_1_64 Bool.true (nat_lit 318749) (ec53021_2797_1_152 P r OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53021_2797_1_22 (nat_lit 0) ec53021_2797_1_60 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec53021_2797_1_146 P r)) (ec53021_2797_1_147 P r ec53021_2797_1_7 ec53021_2797_1_22 ec53021_2797_1_32 (ec53021_2797_1_172 P r)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (ec53021_2797_1_184 P r)

theorem ec53021_2797_1_194 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2797_1_146 P r) (Nat.mul (Nat.succ (nat_lit 9599)) ec53021_2797_1_125) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2797_1_150 P r ec53021_2797_1_125 Bool.false (nat_lit 9599) (ec53021_2797_1_192 P r)

theorem ec53021_2797_1_195 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2797_1_146 P r) ec53021_2797_1_107 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2797_1_146 P r) (Nat.add ec53021_2797_1_127 ec53021_2797_1_107) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2797_1_153 P r ec53021_2797_1_127 ec53021_2797_1_107 Bool.false Bool.false (ec53021_2797_1_194 P r)

theorem ec53021_2797_1_196 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2797_1_146 P r) (Nat.add ec53021_2797_1_108 ec53021_2797_1_112) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2797_1_187 P r (ec53021_2797_1_183 P r)

theorem ec53021_2797_1_197 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2797_1_146 P r) ec53021_2797_1_134 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2797_1_146 P r) (Nat.add ec53021_2797_1_131 ec53021_2797_1_134) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2797_1_153 P r ec53021_2797_1_131 ec53021_2797_1_134 Bool.false Bool.false (ec53021_2797_1_196 P r)

theorem ec53021_2797_1_198 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2797_1_146 P r) (Nat.add ec53021_2797_1_114 ec53021_2797_1_135) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2797_1_153 P r ec53021_2797_1_114 ec53021_2797_1_135 Bool.false Bool.false (ec53021_2797_1_150 P r ec53021_2797_1_113 Bool.false (nat_lit 63) (ec53021_2797_1_154 P r (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 214) (ec53021_2797_1_20 P)) (ec53021_2797_1_51 P) ec53021_2797_1_87 ec53021_2797_1_81 (ec53021_2797_1_156 P r (ec53021_2797_1_20 P) ec53021_2797_1_83 (nat_lit 214) (ec53021_2797_1_148 P r ec53021_2797_1_40 (ec53021_2797_1_20 P) (ec53021_2797_1_129 P) (ec53021_2797_1_164 P r))) (ec53021_2797_1_147 P r ec53021_2797_1_37 (ec53021_2797_1_51 P) ec53021_2797_1_123 (ec53021_2797_1_166 P r)) (ec53021_2797_1_38 P).2.1)) (ec53021_2797_1_189 P r)

theorem ec53021_2797_1_199 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2797_1_146 P r) (Nat.add ec53021_2797_1_127 ec53021_2797_1_107) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2797_1_195 P r (ec53021_2797_1_182 P r)

theorem ec53021_2797_1_200 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2797_1_146 P r) (Nat.add ec53021_2797_1_131 ec53021_2797_1_134) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2797_1_197 P r (ec53021_2797_1_190 P r)

theorem ec53021_2797_1_201 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2797_1_146 P r) (Nat.add ec53021_2797_1_111 ec53021_2797_1_133) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2797_1_153 P r ec53021_2797_1_111 ec53021_2797_1_133 Bool.false Bool.false (ec53021_2797_1_150 P r ec53021_2797_1_109 Bool.false (nat_lit 9599) (ec53021_2797_1_154 P r ec53021_2797_1_11 ec53021_2797_1_77 ec53021_2797_1_57 ec53021_2797_1_92 (ec53021_2797_1_148 P r (nat_lit 1) ec53021_2797_1_11 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3490800)) (ec53021_2797_1_173 P r)) (ec53021_2797_1_147 P r ec53021_2797_1_49 ec53021_2797_1_77 (ec53021_2797_1_139 P) (ec53021_2797_1_159 P r)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.liftUnit Bool.true ec53021_2797_1_71 Bool.false (nat_lit 10000000000) (nat_lit 1) ec53021_2797_1_58))) (ec53021_2797_1_199 P r)

theorem ec53021_2797_1_202 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2797_1_146 P r) ec53021_2797_1_142 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2797_1_146 P r) (Nat.add ec53021_2797_1_138 ec53021_2797_1_142) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2797_1_153 P r ec53021_2797_1_138 ec53021_2797_1_142 Bool.false Bool.false (ec53021_2797_1_201 P r)

theorem ec53021_2797_1_203 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2797_1_146 P r) (Nat.add ec53021_2797_1_138 ec53021_2797_1_142) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2797_1_202 P r (ec53021_2797_1_200 P r)

theorem ec53021_2797_1_205 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2797_1_146 P r) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2797_1_146 P r) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2797_1_146 P r) (Nat.add k l) (Bool.or s t) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2797_1_153 P r

theorem ec53021_2797_1_207 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), Not (@LE.le.{0} Real Real.instLE (ec53021_2797_1_73 P) (ec53021_2797_1_1 P r)) → False :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (h : Not (@LE.le.{0} Real Real.instLE (ec53021_2797_1_73 P) (ec53021_2797_1_1 P r))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 3490800) ec53021_2797_1_53 (ec53021_2797_1_143 P r) (Nat.add ec53021_2797_1_157 ec53021_2797_1_158) (ec53021_2797_1_205 P r ec53021_2797_1_157 ec53021_2797_1_158 Bool.true Bool.false (ec53021_2797_1_205 P r ec53021_2797_1_136 ec53021_2797_1_140 Bool.true Bool.false (ec53021_2797_1_205 P r ec53021_2797_1_126 ec53021_2797_1_128 Bool.true Bool.true (ec53021_2797_1_150 P r ec53021_2797_1_122 Bool.true (nat_lit 63) (ec53021_2797_1_152 P r (ec53021_2797_1_204 P r) (ec53021_2797_1_80 P) ec53021_2797_1_95 ec53021_2797_1_84 (ec53021_2797_1_148 P r ec53021_2797_1_52 (ec53021_2797_1_204 P r) (ec53021_2797_1_141 P) (ec53021_2797_1_144 P r)) (ec53021_2797_1_147 P r ec53021_2797_1_41 (ec53021_2797_1_80 P) (ec53021_2797_1_130 P) (ec53021_2797_1_163 P r)) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLt Bool.true (ec53021_2797_1_206 P r) (ec53021_2797_1_73 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe (ec53021_2797_1_73 P) (ec53021_2797_1_206 P r) h) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53021_2797_1_45 P) (ec53021_2797_1_206 P r) (ec53021_2797_1_161 P) (ec53021_2797_1_0 P r))))) (ec53021_2797_1_193 P r)) (ec53021_2797_1_198 P r)) (ec53021_2797_1_203 P r)) (@Eq.refl.{1} Bool Bool.true)

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
lemma hub_big : (P.σ.S ^ 8)^8 ≤ r.hub := by
  exact (@Classical.byContradiction (@LE.le Real Real.instLE (ec53021_2797_1_73 P) (ec53021_2797_1_1 P r)) (ec53021_2797_1_207 P r))

end Plan

/-! ## Assembling on common lists -/

/-! ## Invoking the construction at sufficiently large q -/

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end


