-- Prove2me | Definitions.hex_f9.hex_4f.Def_OAIQ844VE243
-- name    : OAIQ844VE243
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T18:56:11.133036+00:00
-- url     : https://prove2.me/theorems/f94f78a0-3348-5240-9099-849bb999c0dd
-- title:
--   Definitions bundle OAIQ844VE243 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 692 declarations of OpenAI's Lean: 285 definitions and 407 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec96553_3747_1_1001`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec96553_3747_1_1012`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec96553_3747_1_1029`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec96553_3747_1_1031`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec96553_3747_1_1038`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec96553_3747_1_1039`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec96553_3747_1_1041`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec96553_3747_1_1046`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec96553_3747_1_1060`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec96553_3747_1_1068`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec96553_3747_1_1075`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec96553_3747_1_1078`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec96553_3747_1_1080`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec96553_3747_1_1089`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec96553_3747_1_1090`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec96553_3747_1_1099`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec96553_3747_1_1100`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec96553_3747_1_1107`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec96553_3747_1_1110`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec96553_3747_1_1125`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec96553_3747_1_1128`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec96553_3747_1_1140`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec96553_3747_1_1141`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec96553_3747_1_1144`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec96553_3747_1_1145`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec96553_3747_1_1148`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec96553_3747_1_1150`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec96553_3747_1_1168`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec96553_3747_1_1175`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec96553_3747_1_1185`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec96553_3747_1_1186`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec96553_3747_1_1200`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec96553_3747_1_1206`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec96553_3747_1_1208`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec96553_3747_1_1209`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec96553_3747_1_1210`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec96553_3747_1_1215`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec96553_3747_1_1222`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec96553_3747_1_1233`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec96553_3747_1_1235` and 245 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Obstruction_TaylorProbes`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/TaylorProbes.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE226` and `OAIQ844VE227` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE253`, `OAIQ844VE254`, `OAIQ844VE255` and `OAIQ844VE256`.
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
import Definitions.hex_0c.hex_f0.Def_OAIQ844VE226
import Definitions.hex_eb.hex_cf.Def_OAIQ844VE227

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_TaylorProbes
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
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

@[reducible] noncomputable def ec96553_3747_1_715 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_3747_1_702

@[reducible] noncomputable def ec96553_3747_1_717 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_3747_1_702

@[reducible] noncomputable def ec96553_3747_1_723 :
    Nat :=
  ec96553_3747_1_715 (nat_lit 1)

@[reducible] noncomputable def ec96553_3747_1_735 :
    Nat :=
  ec96553_3747_1_717 (nat_lit 1)

@[reducible] noncomputable def ec96553_3747_1_747 :
    Nat :=
  ec96553_3747_1_715 ec96553_3747_1_60

@[reducible] noncomputable def ec96553_3747_1_749 :
    Nat :=
  ec96553_3747_1_717 ec96553_3747_1_60

@[reducible] noncomputable def ec96553_3747_1_760 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec96553_3747_1_749

@[reducible] noncomputable def ec96553_3747_1_761 :
    Nat :=
  ec96553_3747_1_717 ec96553_3747_1_133

@[reducible] noncomputable def ec96553_3747_1_772 :
    Nat :=
  Nat.add (nat_lit 0) ec96553_3747_1_749

@[reducible] noncomputable def ec96553_3747_1_774 :
    Nat :=
  ec96553_3747_1_715 ec96553_3747_1_133

@[reducible] noncomputable def ec96553_3747_1_786 :
    Nat :=
  Nat.mul (nat_lit 2) ec96553_3747_1_761

@[reducible] noncomputable def ec96553_3747_1_791 :
    Nat :=
  ec96553_3747_1_715 ec96553_3747_1_195

@[reducible] noncomputable def ec96553_3747_1_795 :
    Nat :=
  ec96553_3747_1_717 ec96553_3747_1_195

@[reducible] noncomputable def ec96553_3747_1_797 :
    Nat :=
  Nat.mul (nat_lit 10) ec96553_3747_1_774

@[reducible] noncomputable def ec96553_3747_1_801 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 428095487)) ec96553_3747_1_772

@[reducible] noncomputable def ec96553_3747_1_805 :
    Nat :=
  ec96553_3747_1_717 ec96553_3747_1_249

@[reducible] noncomputable def ec96553_3747_1_820 :
    Nat :=
  Nat.add (nat_lit 0) ec96553_3747_1_795

@[reducible] noncomputable def ec96553_3747_1_825 :
    Nat :=
  ec96553_3747_1_715 ec96553_3747_1_249

@[reducible] noncomputable def ec96553_3747_1_841 :
    Nat :=
  ec96553_3747_1_715 ec96553_3747_1_286

@[reducible] noncomputable def ec96553_3747_1_842 :
    Nat :=
  Nat.mul (nat_lit 65536) ec96553_3747_1_825

@[reducible] noncomputable def ec96553_3747_1_845 :
    Nat :=
  ec96553_3747_1_717 ec96553_3747_1_286

@[reducible] noncomputable def ec96553_3747_1_851 :
    Nat :=
  ec96553_3747_1_34 ec96553_3747_1_820

@[reducible] noncomputable def ec96553_3747_1_855 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_3747_1_837

@[reducible] noncomputable def ec96553_3747_1_856 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_3747_1_837

@[reducible] noncomputable def ec96553_3747_1_865 :
    Nat :=
  Nat.mul (nat_lit 594) ec96553_3747_1_841

@[reducible] noncomputable def ec96553_3747_1_872 :
    Nat :=
  ec96553_3747_1_855 (nat_lit 1)

@[reducible] noncomputable def ec96553_3747_1_877 :
    Nat :=
  ec96553_3747_1_717 ec96553_3747_1_353

@[reducible] noncomputable def ec96553_3747_1_880 :
    Nat :=
  Nat.mul (nat_lit 3) ec96553_3747_1_845

@[reducible] noncomputable def ec96553_3747_1_885 :
    Nat :=
  ec96553_3747_1_856 (nat_lit 1)

@[reducible] noncomputable def ec96553_3747_1_899 :
    Nat :=
  ec96553_3747_1_715 ec96553_3747_1_397

@[reducible] noncomputable def ec96553_3747_1_900 :
    Nat :=
  ec96553_3747_1_856 ec96553_3747_1_47

@[reducible] noncomputable def ec96553_3747_1_901 :
    Nat :=
  ec96553_3747_1_717 ec96553_3747_1_397

@[reducible] noncomputable def ec96553_3747_1_906 :
    Nat :=
  ec96553_3747_1_855 ec96553_3747_1_47

@[reducible] noncomputable def ec96553_3747_1_920 :
    Nat :=
  ec96553_3747_1_855 ec96553_3747_1_104

@[reducible] noncomputable def ec96553_3747_1_923 :
    Nat :=
  ec96553_3747_1_717 ec96553_3747_1_406

@[reducible] noncomputable def ec96553_3747_1_929 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec96553_3747_1_906

@[reducible] noncomputable def ec96553_3747_1_931 :
    Nat :=
  Nat.add (nat_lit 0) ec96553_3747_1_906

@[reducible] noncomputable def ec96553_3747_1_940 :
    Nat :=
  ec96553_3747_1_715 ec96553_3747_1_406

@[reducible] noncomputable def ec96553_3747_1_943 :
    Nat :=
  ec96553_3747_1_856 ec96553_3747_1_104

@[reducible] noncomputable def ec96553_3747_1_949 :
    Nat :=
  ec96553_3747_1_715 ec96553_3747_1_441

@[reducible] noncomputable def ec96553_3747_1_952 :
    Nat :=
  ec96553_3747_1_855 ec96553_3747_1_194

@[reducible] noncomputable def ec96553_3747_1_954 :
    Nat :=
  Nat.add (nat_lit 0) ec96553_3747_1_920

@[reducible] noncomputable def ec96553_3747_1_965 :
    Nat :=
  ec96553_3747_1_856 ec96553_3747_1_194

@[reducible] noncomputable def ec96553_3747_1_969 :
    Nat :=
  ec96553_3747_1_717 ec96553_3747_1_441

@[reducible] noncomputable def ec96553_3747_1_978 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 1712381943)) ec96553_3747_1_931

@[reducible] noncomputable def ec96553_3747_1_986 :
    Nat :=
  ec96553_3747_1_855 ec96553_3747_1_248

@[reducible] noncomputable def ec96553_3747_1_991 :
    Nat :=
  Nat.mul (nat_lit 65536) ec96553_3747_1_965

@[reducible] noncomputable def ec96553_3747_1_992 :
    Nat :=
  ec96553_3747_1_856 ec96553_3747_1_248

@[reducible] noncomputable def ec96553_3747_1_998 :
    Nat :=
  ec96553_3747_1_715 ec96553_3747_1_463

@[reducible] noncomputable def ec96553_3747_1_1001 :
    Nat :=
  ec96553_3747_1_717 ec96553_3747_1_463

@[reducible] noncomputable def ec96553_3747_1_1012 :
    Nat :=
  ec96553_3747_1_56 ec96553_3747_1_954

@[reducible] noncomputable def ec96553_3747_1_1029 :
    Nat :=
  Nat.mul (nat_lit 3) ec96553_3747_1_986

@[reducible] noncomputable def ec96553_3747_1_1031 :
    Nat :=
  ec96553_3747_1_855 ec96553_3747_1_306

@[reducible] noncomputable def ec96553_3747_1_1038 :
    Nat :=
  Nat.mul (nat_lit 594) ec96553_3747_1_992

@[reducible] noncomputable def ec96553_3747_1_1039 :
    Nat :=
  ec96553_3747_1_715 ec96553_3747_1_483

@[reducible] noncomputable def ec96553_3747_1_1041 :
    Nat :=
  ec96553_3747_1_856 ec96553_3747_1_306

@[reducible] noncomputable def ec96553_3747_1_1046 :
    Nat :=
  ec96553_3747_1_717 ec96553_3747_1_483

@[reducible] noncomputable def ec96553_3747_1_1060 :
    Nat :=
  ec96553_3747_1_715 ec96553_3747_1_506

@[reducible] noncomputable def ec96553_3747_1_1068 :
    Nat :=
  ec96553_3747_1_717 ec96553_3747_1_506

@[reducible] noncomputable def ec96553_3747_1_1075 :
    Nat :=
  ec96553_3747_1_856 ec96553_3747_1_354

@[reducible] noncomputable def ec96553_3747_1_1078 :
    Nat :=
  Nat.mul (nat_lit 8) ec96553_3747_1_1041

@[reducible] noncomputable def ec96553_3747_1_1080 :
    Nat :=
  ec96553_3747_1_855 ec96553_3747_1_354

@[reducible] noncomputable def ec96553_3747_1_1089 :
    Nat :=
  ec96553_3747_1_717 ec96553_3747_1_529

@[reducible] noncomputable def ec96553_3747_1_1090 :
    Nat :=
  Nat.mul (nat_lit 256) ec96553_3747_1_1068

@[reducible] noncomputable def ec96553_3747_1_1099 :
    Nat :=
  ec96553_3747_1_855 ec96553_3747_1_390

@[reducible] noncomputable def ec96553_3747_1_1100 :
    Nat :=
  ec96553_3747_1_715 ec96553_3747_1_529

@[reducible] noncomputable def ec96553_3747_1_1107 :
    Nat :=
  ec96553_3747_1_856 ec96553_3747_1_390

@[reducible] noncomputable def ec96553_3747_1_1110 :
    Nat :=
  Nat.mul (nat_lit 10) ec96553_3747_1_1060

@[reducible] noncomputable def ec96553_3747_1_1125 :
    Nat :=
  ec96553_3747_1_855 ec96553_3747_1_409

@[reducible] noncomputable def ec96553_3747_1_1128 :
    Nat :=
  ec96553_3747_1_715 ec96553_3747_1_544

@[reducible] noncomputable def ec96553_3747_1_1140 :
    Nat :=
  ec96553_3747_1_717 ec96553_3747_1_544

@[reducible] noncomputable def ec96553_3747_1_1141 :
    Nat :=
  ec96553_3747_1_856 ec96553_3747_1_409

@[reducible] noncomputable def ec96553_3747_1_1144 :
    Nat :=
  ec96553_3747_1_855 ec96553_3747_1_439

@[reducible] noncomputable def ec96553_3747_1_1145 :
    Nat :=
  ec96553_3747_1_717 ec96553_3747_1_578

@[reducible] noncomputable def ec96553_3747_1_1148 :
    Nat :=
  ec96553_3747_1_715 ec96553_3747_1_578

@[reducible] noncomputable def ec96553_3747_1_1150 :
    Nat :=
  ec96553_3747_1_856 ec96553_3747_1_439

@[reducible] noncomputable def ec96553_3747_1_1168 :
    Nat :=
  ec96553_3747_1_717 ec96553_3747_1_597

@[reducible] noncomputable def ec96553_3747_1_1175 :
    Nat :=
  ec96553_3747_1_856 ec96553_3747_1_466

@[reducible] noncomputable def ec96553_3747_1_1185 :
    Nat :=
  ec96553_3747_1_855 ec96553_3747_1_466

@[reducible] noncomputable def ec96553_3747_1_1186 :
    Nat :=
  ec96553_3747_1_715 ec96553_3747_1_597

@[reducible] noncomputable def ec96553_3747_1_1200 :
    Nat :=
  Nat.mul (nat_lit 256) ec96553_3747_1_1185

@[reducible] noncomputable def ec96553_3747_1_1206 :
    Nat :=
  ec96553_3747_1_717 ec96553_3747_1_618

@[reducible] noncomputable def ec96553_3747_1_1208 :
    Nat :=
  Nat.mul (nat_lit 10) ec96553_3747_1_1175

@[reducible] noncomputable def ec96553_3747_1_1209 :
    Nat :=
  ec96553_3747_1_855 ec96553_3747_1_495

@[reducible] noncomputable def ec96553_3747_1_1210 :
    Nat :=
  ec96553_3747_1_856 ec96553_3747_1_495

@[reducible] noncomputable def ec96553_3747_1_1215 :
    Nat :=
  ec96553_3747_1_715 ec96553_3747_1_618

@[reducible] noncomputable def ec96553_3747_1_1222 :
    Nat :=
  Nat.mul (nat_lit 2) ec96553_3747_1_1209

@[reducible] noncomputable def ec96553_3747_1_1233 :
    Nat :=
  ec96553_3747_1_855 ec96553_3747_1_513

@[reducible] noncomputable def ec96553_3747_1_1235 :
    Nat :=
  ec96553_3747_1_715 ec96553_3747_1_637

@[reducible] noncomputable def ec96553_3747_1_1236 :
    Nat :=
  ec96553_3747_1_717 ec96553_3747_1_637

@[reducible] noncomputable def ec96553_3747_1_1238 :
    Nat :=
  Nat.mul (nat_lit 100) ec96553_3747_1_1215

@[reducible] noncomputable def ec96553_3747_1_1248 :
    Nat :=
  ec96553_3747_1_856 ec96553_3747_1_513

@[reducible] noncomputable def ec96553_3747_1_1255 :
    Nat :=
  ec96553_3747_1_717 ec96553_3747_1_653

@[reducible] noncomputable def ec96553_3747_1_1260 :
    Nat :=
  ec96553_3747_1_856 ec96553_3747_1_537

@[reducible] noncomputable def ec96553_3747_1_1268 :
    Nat :=
  ec96553_3747_1_715 ec96553_3747_1_653

@[reducible] noncomputable def ec96553_3747_1_1271 :
    Nat :=
  ec96553_3747_1_855 ec96553_3747_1_537

@[reducible] noncomputable def ec96553_3747_1_1287 :
    Nat :=
  ec96553_3747_1_855 ec96553_3747_1_546

@[reducible] noncomputable def ec96553_3747_1_1288 :
    Nat :=
  ec96553_3747_1_715 ec96553_3747_1_666

@[reducible] noncomputable def ec96553_3747_1_1293 :
    Nat :=
  ec96553_3747_1_856 ec96553_3747_1_546

@[reducible] noncomputable def ec96553_3747_1_1294 :
    Nat :=
  ec96553_3747_1_717 ec96553_3747_1_666

@[reducible] noncomputable def ec96553_3747_1_1302 :
    Nat :=
  Nat.mul (nat_lit 2) ec96553_3747_1_1288

@[reducible] noncomputable def ec96553_3747_1_1308 :
    Nat :=
  ec96553_3747_1_855 ec96553_3747_1_582

@[reducible] noncomputable def ec96553_3747_1_1312 :
    Nat :=
  ec96553_3747_1_717 ec96553_3747_1_687

@[reducible] noncomputable def ec96553_3747_1_1320 :
    Nat :=
  ec96553_3747_1_715 ec96553_3747_1_687

@[reducible] noncomputable def ec96553_3747_1_1323 :
    Nat :=
  ec96553_3747_1_856 ec96553_3747_1_582

@[reducible] noncomputable def ec96553_3747_1_1325 :
    Nat :=
  Nat.mul (nat_lit 100) ec96553_3747_1_1293

@[reducible] noncomputable def ec96553_3747_1_1337 :
    Nat :=
  ec96553_3747_1_855 ec96553_3747_1_592

@[reducible] noncomputable def ec96553_3747_1_1338 :
    Nat :=
  ec96553_3747_1_856 ec96553_3747_1_592

@[reducible] noncomputable def ec96553_3747_1_1354 :
    Nat :=
  ec96553_3747_1_856 ec96553_3747_1_616

@[reducible] noncomputable def ec96553_3747_1_1364 :
    Nat :=
  ec96553_3747_1_855 ec96553_3747_1_616

@[reducible] noncomputable def ec96553_3747_1_1372 :
    Nat :=
  ec96553_3747_1_855 ec96553_3747_1_627

@[reducible] noncomputable def ec96553_3747_1_1383 :
    Nat :=
  ec96553_3747_1_856 ec96553_3747_1_627

@[reducible] noncomputable def ec96553_3747_1_1391 :
    Nat :=
  ec96553_3747_1_855 ec96553_3747_1_654

@[reducible] noncomputable def ec96553_3747_1_1392 :
    Nat :=
  Nat.mul (nat_lit 2) ec96553_3747_1_1372

@[reducible] noncomputable def ec96553_3747_1_1407 :
    Nat :=
  ec96553_3747_1_856 ec96553_3747_1_654

@[reducible] noncomputable def ec96553_3747_1_1408 :
    Nat :=
  Nat.mul (nat_lit 10) ec96553_3747_1_1383

@[reducible] noncomputable def ec96553_3747_1_1412 :
    Nat :=
  ec96553_3747_1_856 ec96553_3747_1_672

@[reducible] noncomputable def ec96553_3747_1_1419 :
    Nat :=
  ec96553_3747_1_855 ec96553_3747_1_672

@[reducible] noncomputable def ec96553_3747_1_1434 :
    Nat :=
  ec96553_3747_1_855 ec96553_3747_1_695

@[reducible] noncomputable def ec96553_3747_1_1441 :
    Nat :=
  ec96553_3747_1_856 ec96553_3747_1_695

@[reducible] noncomputable def ec96553_3747_1_1459 :
    Nat :=
  ec96553_3747_1_856 ec96553_3747_1_706

@[reducible] noncomputable def ec96553_3747_1_1462 :
    Nat :=
  ec96553_3747_1_855 ec96553_3747_1_706

@[reducible] noncomputable def ec96553_3747_1_1468 :
    Nat :=
  ec96553_3747_1_856 ec96553_3747_1_720

@[reducible] noncomputable def ec96553_3747_1_1477 :
    Nat :=
  ec96553_3747_1_855 ec96553_3747_1_720

@[reducible] noncomputable def ec96553_3747_1_1482 :
    Nat :=
  ec96553_3747_1_855 ec96553_3747_1_755

@[reducible] noncomputable def ec96553_3747_1_1491 :
    Nat :=
  Nat.add ec96553_3747_1_747 ec96553_3747_1_845

@[reducible] noncomputable def ec96553_3747_1_1493 :
    Nat :=
  ec96553_3747_1_856 ec96553_3747_1_755

@[reducible] noncomputable def ec96553_3747_1_1502 :
    Nat :=
  Nat.add ec96553_3747_1_841 ec96553_3747_1_761

@[reducible] noncomputable def ec96553_3747_1_1503 :
    Nat :=
  ec96553_3747_1_856 ec96553_3747_1_763

@[reducible] noncomputable def ec96553_3747_1_1509 :
    Nat :=
  ec96553_3747_1_855 ec96553_3747_1_763

@[reducible] noncomputable def ec96553_3747_1_1510 :
    Nat :=
  ec96553_3747_1_32 ec96553_3747_1_1491

@[reducible] noncomputable def ec96553_3747_1_1514 :
    Nat :=
  ec96553_3747_1_856 ec96553_3747_1_784

@[reducible] noncomputable def ec96553_3747_1_1517 :
    Nat :=
  Nat.mul (nat_lit 2) ec96553_3747_1_1509

@[reducible] noncomputable def ec96553_3747_1_1524 :
    Nat :=
  ec96553_3747_1_855 ec96553_3747_1_784

@[reducible] noncomputable def ec96553_3747_1_1528 :
    Nat :=
  ec96553_3747_1_52 ec96553_3747_1_1502

@[reducible] noncomputable def ec96553_3747_1_1529 :
    Nat :=
  ec96553_3747_1_855 ec96553_3747_1_809

@[reducible] noncomputable def ec96553_3747_1_1532 :
    Nat :=
  Nat.add ec96553_3747_1_801 ec96553_3747_1_851

@[reducible] noncomputable def ec96553_3747_1_1536 :
    Nat :=
  ec96553_3747_1_856 ec96553_3747_1_809

@[reducible] noncomputable def ec96553_3747_1_1538 :
    Nat :=
  Nat.add ec96553_3747_1_723 ec96553_3747_1_949

@[reducible] noncomputable def ec96553_3747_1_1558 :
    Nat :=
  Nat.add ec96553_3747_1_805 ec96553_3747_1_880

@[reducible] noncomputable def ec96553_3747_1_1594 :
    Nat :=
  Nat.add ec96553_3747_1_797 ec96553_3747_1_1039

@[reducible] noncomputable def ec96553_3747_1_1609 :
    Nat :=
  Nat.add ec96553_3747_1_900 ec96553_3747_1_986

@[reducible] noncomputable def ec96553_3747_1_1612 :
    Nat :=
  Nat.add ec96553_3747_1_791 ec96553_3747_1_1140

@[reducible] noncomputable def ec96553_3747_1_1617 :
    Nat :=
  Nat.add ec96553_3747_1_998 ec96553_3747_1_923

@[reducible] noncomputable def ec96553_3747_1_1619 :
    Nat :=
  ec96553_3747_1_34 ec96553_3747_1_1612

@[reducible] noncomputable def ec96553_3747_1_1622 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 1720770559)) ec96553_3747_1_1609

@[reducible] noncomputable def ec96553_3747_1_1624 :
    Nat :=
  Nat.add ec96553_3747_1_865 ec96553_3747_1_1090

@[reducible] noncomputable def ec96553_3747_1_1629 :
    Nat :=
  Nat.add ec96553_3747_1_1186 ec96553_3747_1_786

@[reducible] noncomputable def ec96553_3747_1_1633 :
    Nat :=
  ec96553_3747_1_11 ec96553_3747_1_1617

@[reducible] noncomputable def ec96553_3747_1_1636 :
    Nat :=
  Nat.add ec96553_3747_1_952 ec96553_3747_1_1029

@[reducible] noncomputable def ec96553_3747_1_1638 :
    Nat :=
  Nat.add ec96553_3747_1_978 ec96553_3747_1_1012

@[reducible] noncomputable def ec96553_3747_1_1648 :
    Nat :=
  ec96553_3747_1_34 ec96553_3747_1_1629

@[reducible] noncomputable def ec96553_3747_1_1649 :
    Nat :=
  ec96553_3747_1_22 ec96553_3747_1_1624

@[reducible] noncomputable def ec96553_3747_1_1660 :
    Nat :=
  Nat.add ec96553_3747_1_1100 ec96553_3747_1_969

@[reducible] noncomputable def ec96553_3747_1_1661 :
    Nat :=
  Nat.add ec96553_3747_1_1294 ec96553_3747_1_760

@[reducible] noncomputable def ec96553_3747_1_1672 :
    Nat :=
  ec96553_3747_1_34 ec96553_3747_1_1660

@[reducible] noncomputable def ec96553_3747_1_1674 :
    Nat :=
  Nat.add ec96553_3747_1_1110 ec96553_3747_1_1046

@[reducible] noncomputable def ec96553_3747_1_1682 :
    Nat :=
  Nat.add ec96553_3747_1_940 ec96553_3747_1_1206

@[reducible] noncomputable def ec96553_3747_1_1686 :
    Nat :=
  ec96553_3747_1_11 ec96553_3747_1_1674

@[reducible] noncomputable def ec96553_3747_1_1694 :
    Nat :=
  ec96553_3747_1_11 ec96553_3747_1_1682

@[reducible] noncomputable def ec96553_3747_1_1698 :
    Nat :=
  Nat.add ec96553_3747_1_943 ec96553_3747_1_1271

@[reducible] noncomputable def ec96553_3747_1_1700 :
    Nat :=
  Nat.add ec96553_3747_1_1302 ec96553_3747_1_877

@[reducible] noncomputable def ec96553_3747_1_1705 :
    Nat :=
  Nat.add ec96553_3747_1_1141 ec96553_3747_1_1099

@[reducible] noncomputable def ec96553_3747_1_1710 :
    Nat :=
  Nat.add ec96553_3747_1_1038 ec96553_3747_1_1200

@[reducible] noncomputable def ec96553_3747_1_1711 :
    Nat :=
  Nat.add ec96553_3747_1_1145 ec96553_3747_1_1089

@[reducible] noncomputable def ec96553_3747_1_1714 :
    Nat :=
  Nat.add ec96553_3747_1_1320 ec96553_3747_1_901

@[reducible] noncomputable def ec96553_3747_1_1718 :
    Nat :=
  ec96553_3747_1_56 ec96553_3747_1_1698

@[reducible] noncomputable def ec96553_3747_1_1720 :
    Nat :=
  ec96553_3747_1_49 ec96553_3747_1_1705

@[reducible] noncomputable def ec96553_3747_1_1736 :
    Nat :=
  ec96553_3747_1_34 ec96553_3747_1_1711

@[reducible] noncomputable def ec96553_3747_1_1738 :
    Nat :=
  ec96553_3747_1_34 ec96553_3747_1_1714

@[reducible] noncomputable def ec96553_3747_1_1739 :
    Nat :=
  ec96553_3747_1_20 ec96553_3747_1_1710

@[reducible] noncomputable def ec96553_3747_1_1764 :
    Nat :=
  Nat.add ec96553_3747_1_1235 ec96553_3747_1_1128

@[reducible] noncomputable def ec96553_3747_1_1766 :
    Nat :=
  Nat.add ec96553_3747_1_885 ec96553_3747_1_1412

@[reducible] noncomputable def ec96553_3747_1_1767 :
    Nat :=
  Nat.add ec96553_3747_1_1391 ec96553_3747_1_906

@[reducible] noncomputable def ec96553_3747_1_1769 :
    Nat :=
  Nat.add ec96553_3747_1_1208 ec96553_3747_1_1144

@[reducible] noncomputable def ec96553_3747_1_1776 :
    Nat :=
  Nat.add ec96553_3747_1_1107 ec96553_3747_1_1287

@[reducible] noncomputable def ec96553_3747_1_1779 :
    Nat :=
  Nat.add ec96553_3747_1_1206 ec96553_3747_1_1168

@[reducible] noncomputable def ec96553_3747_1_1781 :
    Nat :=
  ec96553_3747_1_49 ec96553_3747_1_1769

@[reducible] noncomputable def ec96553_3747_1_1792 :
    Nat :=
  Nat.add ec96553_3747_1_1364 ec96553_3747_1_1031

@[reducible] noncomputable def ec96553_3747_1_1798 :
    Nat :=
  Nat.add ec96553_3747_1_992 ec96553_3747_1_1372

@[reducible] noncomputable def ec96553_3747_1_1803 :
    Nat :=
  ec96553_3747_1_49 ec96553_3747_1_1776

@[reducible] noncomputable def ec96553_3747_1_1811 :
    Nat :=
  Nat.add ec96553_3747_1_1210 ec96553_3747_1_1233

@[reducible] noncomputable def ec96553_3747_1_1813 :
    Nat :=
  ec96553_3747_1_58 ec96553_3747_1_1798

@[reducible] noncomputable def ec96553_3747_1_1828 :
    Nat :=
  ec96553_3747_1_4 ec96553_3747_1_1811

@[reducible] noncomputable def ec96553_3747_1_1831 :
    Nat :=
  Nat.add ec96553_3747_1_1238 ec96553_3747_1_1255

@[reducible] noncomputable def ec96553_3747_1_1834 :
    Nat :=
  Nat.add ec96553_3747_1_1268 ec96553_3747_1_1236

@[reducible] noncomputable def ec96553_3747_1_1845 :
    Nat :=
  ec96553_3747_1_34 ec96553_3747_1_1834

@[reducible] noncomputable def ec96553_3747_1_1848 :
    Nat :=
  ec96553_3747_1_34 ec96553_3747_1_1831

@[reducible] noncomputable def ec96553_3747_1_1855 :
    Nat :=
  Nat.add ec96553_3747_1_1509 ec96553_3747_1_929

@[reducible] noncomputable def ec96553_3747_1_1866 :
    Nat :=
  Nat.add ec96553_3747_1_1323 ec96553_3747_1_1260

@[reducible] noncomputable def ec96553_3747_1_1867 :
    Nat :=
  Nat.add ec96553_3747_1_1408 ec96553_3747_1_1150

@[reducible] noncomputable def ec96553_3747_1_1879 :
    Nat :=
  Nat.add ec96553_3747_1_899 ec96553_3747_1_1558

@[reducible] noncomputable def ec96553_3747_1_1890 :
    Nat :=
  ec96553_3747_1_34 ec96553_3747_1_1879

@[reducible] noncomputable def ec96553_3747_1_1892 :
    Nat :=
  Nat.add ec96553_3747_1_1325 ec96553_3747_1_1337

@[reducible] noncomputable def ec96553_3747_1_1895 :
    Nat :=
  Nat.add ec96553_3747_1_1338 ec96553_3747_1_1308

@[reducible] noncomputable def ec96553_3747_1_1899 :
    Nat :=
  Nat.add ec96553_3747_1_1078 ec96553_3747_1_1524

@[reducible] noncomputable def ec96553_3747_1_1905 :
    Nat :=
  ec96553_3747_1_56 ec96553_3747_1_1895

@[reducible] noncomputable def ec96553_3747_1_1906 :
    Nat :=
  ec96553_3747_1_56 ec96553_3747_1_1892

@[reducible] noncomputable def ec96553_3747_1_1919 :
    Nat :=
  Nat.add ec96553_3747_1_1536 ec96553_3747_1_1080

@[reducible] noncomputable def ec96553_3747_1_1931 :
    Nat :=
  ec96553_3747_1_56 ec96553_3747_1_1919

@[reducible] noncomputable def ec96553_3747_1_1936 :
    Nat :=
  Nat.add ec96553_3747_1_1493 ec96553_3747_1_1222

@[reducible] noncomputable def ec96553_3747_1_1938 :
    Nat :=
  Nat.add ec96553_3747_1_1594 ec96553_3747_1_1001

@[reducible] noncomputable def ec96553_3747_1_1942 :
    Nat :=
  Nat.add ec96553_3747_1_1287 ec96553_3747_1_1477

@[reducible] noncomputable def ec96553_3747_1_1945 :
    Nat :=
  ec96553_3747_1_11 ec96553_3747_1_1938

@[reducible] noncomputable def ec96553_3747_1_1946 :
    Nat :=
  ec96553_3747_1_77 ec96553_3747_1_1936

@[reducible] noncomputable def ec96553_3747_1_1955 :
    Nat :=
  Nat.add ec96553_3747_1_842 ec96553_3747_1_1661

@[reducible] noncomputable def ec96553_3747_1_1962 :
    Nat :=
  ec96553_3747_1_66 ec96553_3747_1_1955

@[reducible] noncomputable def ec96553_3747_1_1964 :
    Nat :=
  Nat.add ec96553_3747_1_1441 ec96553_3747_1_1419

@[reducible] noncomputable def ec96553_3747_1_1967 :
    Nat :=
  Nat.add ec96553_3747_1_1538 ec96553_3747_1_1312

@[reducible] noncomputable def ec96553_3747_1_1968 :
    Nat :=
  Nat.add ec96553_3747_1_1468 ec96553_3747_1_1392

@[reducible] noncomputable def ec96553_3747_1_1979 :
    Nat :=
  ec96553_3747_1_56 ec96553_3747_1_1964

@[reducible] noncomputable def ec96553_3747_1_1984 :
    Nat :=
  Nat.add ec96553_3747_1_1462 ec96553_3747_1_1434

@[reducible] noncomputable def ec96553_3747_1_1991 :
    Nat :=
  ec96553_3747_1_56 ec96553_3747_1_1968

@[reducible] noncomputable def ec96553_3747_1_1995 :
    Nat :=
  ec96553_3747_1_34 ec96553_3747_1_1967

@[reducible] noncomputable def ec96553_3747_1_1998 :
    Nat :=
  Nat.add ec96553_3747_1_1075 ec96553_3747_1_1636

@[reducible] noncomputable def ec96553_3747_1_2000 :
    Nat :=
  Nat.add ec96553_3747_1_1764 ec96553_3747_1_735

@[reducible] noncomputable def ec96553_3747_1_2005 :
    Nat :=
  ec96553_3747_1_56 ec96553_3747_1_1984

@[reducible] noncomputable def ec96553_3747_1_2009 :
    Nat :=
  Nat.add ec96553_3747_1_1407 ec96553_3747_1_1517

@[reducible] noncomputable def ec96553_3747_1_2012 :
    Nat :=
  ec96553_3747_1_34 ec96553_3747_1_2000

@[reducible] noncomputable def ec96553_3747_1_2013 :
    Nat :=
  ec96553_3747_1_56 ec96553_3747_1_1998

@[reducible] noncomputable def ec96553_3747_1_2025 :
    Nat :=
  ec96553_3747_1_4 ec96553_3747_1_2009

@[reducible] noncomputable def ec96553_3747_1_2044 :
    Nat :=
  Nat.add ec96553_3747_1_1514 ec96553_3747_1_1482

@[reducible] noncomputable def ec96553_3747_1_2062 :
    Nat :=
  ec96553_3747_1_77 ec96553_3747_1_2044

@[reducible] noncomputable def ec96553_3747_1_2089 :
    Nat :=
  Nat.add ec96553_3747_1_1866 ec96553_3747_1_872

@[reducible] noncomputable def ec96553_3747_1_2093 :
    Nat :=
  ec96553_3747_1_56 ec96553_3747_1_2089

@[reducible] noncomputable def ec96553_3747_1_2096 :
    Nat :=
  Nat.add ec96553_3747_1_1148 ec96553_3747_1_1779

@[reducible] noncomputable def ec96553_3747_1_2097 :
    Nat :=
  Nat.add ec96553_3747_1_991 ec96553_3747_1_1855

@[reducible] noncomputable def ec96553_3747_1_2102 :
    Nat :=
  ec96553_3747_1_34 ec96553_3747_1_2096

@[reducible] noncomputable def ec96553_3747_1_2105 :
    Nat :=
  ec96553_3747_1_4 ec96553_3747_1_2097

@[reducible] noncomputable def ec96553_3747_1_2111 :
    Nat :=
  Nat.add ec96553_3747_1_1248 ec96553_3747_1_1792

@[reducible] noncomputable def ec96553_3747_1_2122 :
    Nat :=
  ec96553_3747_1_4 ec96553_3747_1_2111

@[reducible] noncomputable def ec96553_3747_1_2125 :
    Nat :=
  Nat.add ec96553_3747_1_1867 ec96553_3747_1_1125

@[reducible] noncomputable def ec96553_3747_1_2131 :
    Nat :=
  Nat.add ec96553_3747_1_1354 ec96553_3747_1_1767

@[reducible] noncomputable def ec96553_3747_1_2133 :
    Nat :=
  ec96553_3747_1_49 ec96553_3747_1_2125

@[reducible] noncomputable def ec96553_3747_1_2141 :
    Nat :=
  ec96553_3747_1_4 ec96553_3747_1_2131

@[reducible] noncomputable def ec96553_3747_1_2168 :
    Nat :=
  Nat.add ec96553_3747_1_1766 ec96553_3747_1_1529

@[reducible] noncomputable def ec96553_3747_1_2174 :
    Nat :=
  ec96553_3747_1_56 ec96553_3747_1_2168

@[reducible] noncomputable def ec96553_3747_1_2179 :
    Nat :=
  Nat.add ec96553_3747_1_1694 ec96553_3747_1_1619

@[reducible] noncomputable def ec96553_3747_1_2188 :
    Nat :=
  Nat.add ec96553_3747_1_1848 ec96553_3747_1_1528

@[reducible] noncomputable def ec96553_3747_1_2193 :
    Nat :=
  Nat.add ec96553_3747_1_1738 ec96553_3747_1_1633

@[reducible] noncomputable def ec96553_3747_1_2195 :
    Nat :=
  Nat.add ec96553_3747_1_1736 ec96553_3747_1_1648

@[reducible] noncomputable def ec96553_3747_1_2201 :
    Nat :=
  Nat.add ec96553_3747_1_1459 ec96553_3747_1_1942

@[reducible] noncomputable def ec96553_3747_1_2208 :
    Nat :=
  ec96553_3747_1_56 ec96553_3747_1_2201

@[reducible] noncomputable def ec96553_3747_1_2213 :
    Nat :=
  Nat.add ec96553_3747_1_1828 ec96553_3747_1_1638

@[reducible] noncomputable def ec96553_3747_1_2229 :
    Nat :=
  Nat.add ec96553_3747_1_1803 ec96553_3747_1_1718

@[reducible] noncomputable def ec96553_3747_1_2232 :
    Nat :=
  Nat.add ec96553_3747_1_1622 ec96553_3747_1_1906

@[reducible] noncomputable def ec96553_3747_1_2237 :
    Nat :=
  Nat.add ec96553_3747_1_1781 ec96553_3747_1_1739

@[reducible] noncomputable def ec96553_3747_1_2260 :
    Nat :=
  Nat.add ec96553_3747_1_1945 ec96553_3747_1_1686

@[reducible] noncomputable def ec96553_3747_1_2272 :
    Nat :=
  Nat.add ec96553_3747_1_1962 ec96553_3747_1_1845

@[reducible] noncomputable def ec96553_3747_1_2281 :
    Nat :=
  Nat.add ec96553_3747_1_2012 ec96553_3747_1_1890

@[reducible] noncomputable def ec96553_3747_1_2285 :
    Nat :=
  Nat.add ec96553_3747_1_1899 ec96553_3747_1_2013

@[reducible] noncomputable def ec96553_3747_1_2286 :
    Nat :=
  Nat.add ec96553_3747_1_1510 ec96553_3747_1_2188

@[reducible] noncomputable def ec96553_3747_1_2295 :
    Nat :=
  Nat.add ec96553_3747_1_1991 ec96553_3747_1_1946

@[reducible] noncomputable def ec96553_3747_1_2299 :
    Nat :=
  Nat.add ec96553_3747_1_1720 ec96553_3747_1_2133

@[reducible] noncomputable def ec96553_3747_1_2303 :
    Nat :=
  Nat.add ec96553_3747_1_1979 ec96553_3747_1_2005

@[reducible] noncomputable def ec96553_3747_1_2306 :
    Nat :=
  Nat.add ec96553_3747_1_1649 ec96553_3747_1_2179

@[reducible] noncomputable def ec96553_3747_1_2316 :
    Nat :=
  Nat.add ec96553_3747_1_2105 ec96553_3747_1_1905

@[reducible] noncomputable def ec96553_3747_1_2323 :
    Nat :=
  Nat.add ec96553_3747_1_1672 ec96553_3747_1_2195

@[reducible] noncomputable def ec96553_3747_1_2326 :
    Nat :=
  Nat.add ec96553_3747_1_2025 ec96553_3747_1_2062

@[reducible] noncomputable def ec96553_3747_1_2328 :
    Nat :=
  Nat.add ec96553_3747_1_1700 ec96553_3747_1_2193

@[reducible] noncomputable def ec96553_3747_1_2364 :
    Nat :=
  Nat.add ec96553_3747_1_2122 ec96553_3747_1_2141

@[reducible] noncomputable def ec96553_3747_1_2366 :
    Nat :=
  Nat.add ec96553_3747_1_1532 ec96553_3747_1_2286

@[reducible] noncomputable def ec96553_3747_1_2370 :
    Nat :=
  Nat.add ec96553_3747_1_2174 ec96553_3747_1_2093

@[reducible] noncomputable def ec96553_3747_1_2398 :
    Nat :=
  Nat.add ec96553_3747_1_1813 ec96553_3747_1_2303

@[reducible] noncomputable def ec96553_3747_1_2412 :
    Nat :=
  Nat.add ec96553_3747_1_1931 ec96553_3747_1_2299

@[reducible] noncomputable def ec96553_3747_1_2415 :
    Nat :=
  Nat.add ec96553_3747_1_1995 ec96553_3747_1_2281

@[reducible] noncomputable def ec96553_3747_1_2421 :
    Nat :=
  Nat.add ec96553_3747_1_2102 ec96553_3747_1_2272

@[reducible] noncomputable def ec96553_3747_1_2432 :
    Nat :=
  Nat.add ec96553_3747_1_2237 ec96553_3747_1_2229

@[reducible] noncomputable def ec96553_3747_1_2457 :
    Nat :=
  Nat.add ec96553_3747_1_2208 ec96553_3747_1_2316

@[reducible] noncomputable def ec96553_3747_1_2459 :
    Nat :=
  Nat.add ec96553_3747_1_2260 ec96553_3747_1_2306

@[reducible] noncomputable def ec96553_3747_1_2478 :
    Nat :=
  Nat.add ec96553_3747_1_2232 ec96553_3747_1_2364

@[reducible] noncomputable def ec96553_3747_1_2485 :
    Nat :=
  Nat.add ec96553_3747_1_2295 ec96553_3747_1_2326

@[reducible] noncomputable def ec96553_3747_1_2495 :
    Nat :=
  Nat.add ec96553_3747_1_2323 ec96553_3747_1_2328

@[reducible] noncomputable def ec96553_3747_1_2502 :
    Nat :=
  Nat.add ec96553_3747_1_2370 ec96553_3747_1_2285

theorem ec96553_3747_1_2533 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4695638028) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4695638028) ec96553_3747_1_702 (ec96553_3747_1_2523 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4695638028) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4695638028) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4695638028) ec96553_3747_1_702 (ec96553_3747_1_2523 g T a) d t :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 4695638028) ec96553_3747_1_702 (ec96553_3747_1_2523 g T a)

theorem ec96553_3747_1_2534 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4695638028) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4695638028) ec96553_3747_1_702 (ec96553_3747_1_2523 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4695638028) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4695638028) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4695638028) ec96553_3747_1_702 (ec96553_3747_1_2523 g T a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_3747_1_702 d) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 4695638028) ec96553_3747_1_702 (ec96553_3747_1_2523 g T a)

theorem ec96553_3747_1_2535 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4695638028) ec96553_3747_1_702 (ec96553_3747_1_2523 g T a) ec96553_3747_1_702 (ec96553_3747_1_2523 g T a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 4695638028) ec96553_3747_1_702 (ec96553_3747_1_2523 g T a)

theorem ec96553_3747_1_2537 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4695638028) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4695638028) ec96553_3747_1_702 (ec96553_3747_1_2523 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4695638028) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4695638028) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4695638028) ec96553_3747_1_702 (ec96553_3747_1_2523 g T a)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_3747_1_702 d) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 4695638028) ec96553_3747_1_702 (ec96553_3747_1_2523 g T a)

theorem ec96553_3747_1_2538 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2536 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2536 g T a) y l → @Eq.{1} Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2536 g T a) (Nat.add k l) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec96553_3747_1_2536 g T a)

theorem ec96553_3747_1_2539 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2536 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2536 g T a) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2536 g T a) (Nat.add k l) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec96553_3747_1_2536 g T a)

theorem ec96553_3747_1_2540 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2536 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec96553_3747_1_2536 g T a)

theorem ec96553_3747_1_2541 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2536 g T a) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2536 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec96553_3747_1_2536 g T a)

theorem ec96553_3747_1_2542 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2536 g T a) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2536 g T a) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2536 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec96553_3747_1_2536 g T a)

theorem ec96553_3747_1_2543 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2536 g T a) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2536 g T a) (Nat.mul (Nat.succ n) k) s :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec96553_3747_1_2536 g T a)

theorem ec96553_3747_1_2544 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2536 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2536 g T a) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2536 g T a) (Nat.add k l) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec96553_3747_1_2536 g T a)

theorem ec96553_3747_1_2545 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2536 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2536 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec96553_3747_1_2536 g T a)

theorem ec96553_3747_1_2546 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2536 g T a) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2536 g T a) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2536 g T a) (Nat.add k l) (Bool.or s t) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec96553_3747_1_2536 g T a)

theorem ec96553_3747_1_2547 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2536 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2536 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2536 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k l) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec96553_3747_1_2536 g T a)

theorem ec96553_3747_1_2548 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2536 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2536 g T a) y l → @Eq.{1} Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2536 g T a) (Nat.add k l) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec96553_3747_1_2536 g T a)

@[reducible] noncomputable def ec96553_3747_1_2558 :
    Nat :=
  Nat.add ec96553_3747_1_2213 ec96553_3747_1_2478

@[reducible] noncomputable def ec96553_3747_1_2588 :
    Nat :=
  Nat.add ec96553_3747_1_2421 ec96553_3747_1_2415

@[reducible] noncomputable def ec96553_3747_1_2591 :
    Nat :=
  Nat.add ec96553_3747_1_2412 ec96553_3747_1_2432

@[reducible] noncomputable def ec96553_3747_1_2611 :
    Nat :=
  Nat.add ec96553_3747_1_2366 ec96553_3747_1_2495

@[reducible] noncomputable def ec96553_3747_1_2630 :
    Nat :=
  Nat.add ec96553_3747_1_2398 ec96553_3747_1_2485

@[reducible] noncomputable def ec96553_3747_1_2656 :
    Nat :=
  Nat.add ec96553_3747_1_2457 ec96553_3747_1_2502

theorem ec96553_3747_1_2668 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18782552352) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18782552352) ec96553_3747_1_837 (ec96553_3747_1_2660 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18782552352) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18782552352) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18782552352) ec96553_3747_1_837 (ec96553_3747_1_2660 g T a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_3747_1_837 d) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 18782552352) ec96553_3747_1_837 (ec96553_3747_1_2660 g T a)

theorem ec96553_3747_1_2676 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18782552352) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18782552352) ec96553_3747_1_837 (ec96553_3747_1_2660 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18782552352) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18782552352) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18782552352) ec96553_3747_1_837 (ec96553_3747_1_2660 g T a)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_3747_1_837 d) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 18782552352) ec96553_3747_1_837 (ec96553_3747_1_2660 g T a)

theorem ec96553_3747_1_2678 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18782552352) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18782552352) ec96553_3747_1_837 (ec96553_3747_1_2660 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18782552352) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18782552352) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18782552352) ec96553_3747_1_837 (ec96553_3747_1_2660 g T a) d t :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 18782552352) ec96553_3747_1_837 (ec96553_3747_1_2660 g T a)

theorem ec96553_3747_1_2681 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18782552352) ec96553_3747_1_837 (ec96553_3747_1_2660 g T a) ec96553_3747_1_837 (ec96553_3747_1_2660 g T a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 18782552352) ec96553_3747_1_837 (ec96553_3747_1_2660 g T a)

theorem ec96553_3747_1_2684 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2674 g T a) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2674 g T a) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2674 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec96553_3747_1_2674 g T a)

theorem ec96553_3747_1_2686 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2669 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2669 g T a) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2669 g T a) (Nat.add k l) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec96553_3747_1_2669 g T a)

theorem ec96553_3747_1_2689 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2669 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2669 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2669 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k l) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec96553_3747_1_2669 g T a)

theorem ec96553_3747_1_2690 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2669 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2669 g T a) y l → @Eq.{1} Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2669 g T a) (Nat.add k l) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec96553_3747_1_2669 g T a)

theorem ec96553_3747_1_2691 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2674 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2674 g T a) y l → @Eq.{1} Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2674 g T a) (Nat.add k l) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec96553_3747_1_2674 g T a)

theorem ec96553_3747_1_2693 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2669 g T a) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2669 g T a) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2669 g T a) (Nat.add k l) (Bool.or s t) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec96553_3747_1_2669 g T a)

theorem ec96553_3747_1_2695 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2669 g T a) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2669 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec96553_3747_1_2669 g T a)

theorem ec96553_3747_1_2697 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2669 g T a) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2669 g T a) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2669 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec96553_3747_1_2669 g T a)

theorem ec96553_3747_1_2698 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2674 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2674 g T a) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2674 g T a) (Nat.add k l) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec96553_3747_1_2674 g T a)

theorem ec96553_3747_1_2699 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2669 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2669 g T a) y l → @Eq.{1} Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2669 g T a) (Nat.add k l) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec96553_3747_1_2669 g T a)

theorem ec96553_3747_1_2701 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2669 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2669 g T a) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2669 g T a) (Nat.add k l) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec96553_3747_1_2669 g T a)

theorem ec96553_3747_1_2704 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2674 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec96553_3747_1_2674 g T a)

theorem ec96553_3747_1_2706 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2674 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2674 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2674 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k l) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec96553_3747_1_2674 g T a)

theorem ec96553_3747_1_2707 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2674 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2674 g T a) y l → @Eq.{1} Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2674 g T a) (Nat.add k l) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec96553_3747_1_2674 g T a)

theorem ec96553_3747_1_2709 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2669 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec96553_3747_1_2669 g T a)

theorem ec96553_3747_1_2712 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2669 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2669 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec96553_3747_1_2669 g T a)

theorem ec96553_3747_1_2713 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2674 g T a) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2674 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec96553_3747_1_2674 g T a)

theorem ec96553_3747_1_2714 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2674 g T a) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2674 g T a) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2674 g T a) (Nat.add k l) (Bool.or s t) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec96553_3747_1_2674 g T a)

theorem ec96553_3747_1_2715 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2669 g T a) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2669 g T a) (Nat.mul (Nat.succ n) k) s :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec96553_3747_1_2669 g T a)

@[reducible] noncomputable def ec96553_3747_1_2736 :
    Nat :=
  Nat.add ec96553_3747_1_2459 ec96553_3747_1_2588

theorem ec96553_3747_1_2758 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2755 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2755 g T a) y l → @Eq.{1} Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2755 g T a) (Nat.add k l) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec96553_3747_1_2755 g T a)

theorem ec96553_3747_1_2759 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2755 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec96553_3747_1_2755 g T a)

theorem ec96553_3747_1_2762 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2755 g T a) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2755 g T a) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2755 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec96553_3747_1_2755 g T a)

theorem ec96553_3747_1_2765 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) (x : Real) (k : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2755 g T a) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2755 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x)) k :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec96553_3747_1_2755 g T a)

theorem ec96553_3747_1_2766 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2755 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2755 g T a) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2755 g T a) (Nat.add k l) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec96553_3747_1_2755 g T a)

theorem ec96553_3747_1_2767 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2755 g T a) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2755 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec96553_3747_1_2755 g T a)

@[reducible] noncomputable def ec96553_3747_1_2794 :
    Nat :=
  Nat.add ec96553_3747_1_2558 ec96553_3747_1_2630

@[reducible] noncomputable def ec96553_3747_1_2799 :
    Nat :=
  Nat.add ec96553_3747_1_2591 ec96553_3747_1_2656

theorem ec96553_3747_1_2803 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4695638028) ec96553_3747_1_702 (ec96553_3747_1_2523 g T a) ec96553_3747_1_687 (ec96553_3747_1_2500 g T a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2533 g T a ec96553_3747_1_687 (ec96553_3747_1_979 g T) (ec96553_3747_1_2500 g T a) (ec96553_3747_1_2535 g T a)

theorem ec96553_3747_1_2814 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4695638028) ec96553_3747_1_702 (ec96553_3747_1_2523 g T a) ec96553_3747_1_666 (ec96553_3747_1_2482 g T a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2533 g T a ec96553_3747_1_666 (ec96553_3747_1_541 g T a) (ec96553_3747_1_2482 g T a) (ec96553_3747_1_2803 g T a)

theorem ec96553_3747_1_2817 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18782552352) ec96553_3747_1_837 (ec96553_3747_1_2660 g T a) ec96553_3747_1_809 (ec96553_3747_1_2646 g T a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2678 g T a ec96553_3747_1_809 (ec96553_3747_1_979 g T) (ec96553_3747_1_2646 g T a) (ec96553_3747_1_2681 g T a)

theorem ec96553_3747_1_2829 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4695638028) ec96553_3747_1_702 (ec96553_3747_1_2523 g T a) ec96553_3747_1_653 (ec96553_3747_1_2464 g T a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2533 g T a ec96553_3747_1_653 (ec96553_3747_1_462 g) (ec96553_3747_1_2464 g T a) (ec96553_3747_1_2814 g T a)

theorem ec96553_3747_1_2832 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18782552352) ec96553_3747_1_837 (ec96553_3747_1_2660 g T a)) (ec96553_3747_1_762 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_3747_1_837 ec96553_3747_1_784) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2676 g T a ec96553_3747_1_784 (ec96553_3747_1_762 g T) (ec96553_3747_1_2633 g T a) (ec96553_3747_1_2817 g T a)

theorem ec96553_3747_1_2835 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18782552352) ec96553_3747_1_837 (ec96553_3747_1_2660 g T a) ec96553_3747_1_784 (ec96553_3747_1_2633 g T a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2678 g T a ec96553_3747_1_784 (ec96553_3747_1_762 g T) (ec96553_3747_1_2633 g T a) (ec96553_3747_1_2817 g T a)

theorem ec96553_3747_1_2837 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4695638028) ec96553_3747_1_702 (ec96553_3747_1_2523 g T a) ec96553_3747_1_637 (ec96553_3747_1_2454 g T a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2533 g T a ec96553_3747_1_637 (ec96553_3747_1_91 g) (ec96553_3747_1_2454 g T a) (ec96553_3747_1_2829 g T a)

theorem ec96553_3747_1_2841 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2536 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec96553_3747_1_154 T)) ec96553_3747_1_1128 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2536 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec96553_3747_1_91 g) (ec96553_3747_1_154 T))) (Nat.add ec96553_3747_1_1235 ec96553_3747_1_1128) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2547 g T a (ec96553_3747_1_91 g) (ec96553_3747_1_154 T) ec96553_3747_1_1235 ec96553_3747_1_1128 (ec96553_3747_1_2534 g T a ec96553_3747_1_637 (ec96553_3747_1_91 g) (ec96553_3747_1_2454 g T a) (ec96553_3747_1_2829 g T a))

theorem ec96553_3747_1_2852 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2669 g T a) (ec96553_3747_1_947 g T) ec96553_3747_1_1482 → @Eq.{1} Real (ec96553_3747_1_947 g T) (ec96553_3747_1_762 g T) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2669 g T a) (Nat.add ec96553_3747_1_1514 ec96553_3747_1_1482) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2690 g T a (ec96553_3747_1_762 g T) (ec96553_3747_1_947 g T) ec96553_3747_1_1514 ec96553_3747_1_1482 (ec96553_3747_1_2668 g T a ec96553_3747_1_784 (ec96553_3747_1_762 g T) (ec96553_3747_1_2633 g T a) (ec96553_3747_1_2817 g T a))

theorem ec96553_3747_1_2853 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4695638028) ec96553_3747_1_702 (ec96553_3747_1_2523 g T a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec96553_3747_1_83 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_3747_1_702 ec96553_3747_1_618) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2534 g T a ec96553_3747_1_618 (ec96553_3747_1_83 g) (ec96553_3747_1_2446 g T a) (ec96553_3747_1_2837 g T a)

theorem ec96553_3747_1_2854 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4695638028) ec96553_3747_1_702 (ec96553_3747_1_2523 g T a)) (ec96553_3747_1_83 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_3747_1_702 ec96553_3747_1_618) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2537 g T a ec96553_3747_1_618 (ec96553_3747_1_83 g) (ec96553_3747_1_2446 g T a) (ec96553_3747_1_2837 g T a)

theorem ec96553_3747_1_2855 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4695638028) ec96553_3747_1_702 (ec96553_3747_1_2523 g T a) ec96553_3747_1_618 (ec96553_3747_1_2446 g T a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2533 g T a ec96553_3747_1_618 (ec96553_3747_1_83 g) (ec96553_3747_1_2446 g T a) (ec96553_3747_1_2837 g T a)

theorem ec96553_3747_1_2860 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18782552352) ec96553_3747_1_837 (ec96553_3747_1_2660 g T a) ec96553_3747_1_763 (ec96553_3747_1_2609 g T a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2678 g T a ec96553_3747_1_763 (ec96553_3747_1_541 g T a) (ec96553_3747_1_2609 g T a) (ec96553_3747_1_2835 g T a)

theorem ec96553_3747_1_2863 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18782552352) ec96553_3747_1_837 (ec96553_3747_1_2660 g T a)) (ec96553_3747_1_541 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_3747_1_837 ec96553_3747_1_763) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2676 g T a ec96553_3747_1_763 (ec96553_3747_1_541 g T a) (ec96553_3747_1_2609 g T a) (ec96553_3747_1_2835 g T a)

theorem ec96553_3747_1_2865 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18782552352) ec96553_3747_1_837 (ec96553_3747_1_2660 g T a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec96553_3747_1_541 g T a)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_3747_1_837 ec96553_3747_1_763) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2668 g T a ec96553_3747_1_763 (ec96553_3747_1_541 g T a) (ec96553_3747_1_2609 g T a) (ec96553_3747_1_2835 g T a)

theorem ec96553_3747_1_2872 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2536 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) (ec96553_3747_1_83 g))) (Nat.mul (nat_lit 100) ec96553_3747_1_1215) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2545 g T a (ec96553_3747_1_83 g) ec96553_3747_1_1215 (nat_lit 100) (ec96553_3747_1_2853 g T a)

theorem ec96553_3747_1_2875 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2536 g T a) ec96553_3747_1_85 ec96553_3747_1_1168 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2536 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec96553_3747_1_83 g) ec96553_3747_1_85) (Nat.add ec96553_3747_1_1206 ec96553_3747_1_1168) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2542 g T a (ec96553_3747_1_83 g) ec96553_3747_1_85 ec96553_3747_1_1206 ec96553_3747_1_1168 (ec96553_3747_1_2854 g T a)

theorem ec96553_3747_1_2882 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4695638028) ec96553_3747_1_702 (ec96553_3747_1_2523 g T a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec96553_3747_1_85) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_3747_1_702 ec96553_3747_1_597) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2534 g T a ec96553_3747_1_597 ec96553_3747_1_85 (ec96553_3747_1_2437 g T a) (ec96553_3747_1_2855 g T a)

theorem ec96553_3747_1_2883 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4695638028) ec96553_3747_1_702 (ec96553_3747_1_2523 g T a) ec96553_3747_1_597 (ec96553_3747_1_2437 g T a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2533 g T a ec96553_3747_1_597 ec96553_3747_1_85 (ec96553_3747_1_2437 g T a) (ec96553_3747_1_2855 g T a)

theorem ec96553_3747_1_2884 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4695638028) ec96553_3747_1_702 (ec96553_3747_1_2523 g T a)) ec96553_3747_1_85 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_3747_1_702 ec96553_3747_1_597) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2537 g T a ec96553_3747_1_597 ec96553_3747_1_85 (ec96553_3747_1_2437 g T a) (ec96553_3747_1_2855 g T a)

theorem ec96553_3747_1_2893 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2536 g T a) (ec96553_3747_1_462 g) ec96553_3747_1_1255 → @Eq.{1} Real (ec96553_3747_1_462 g) (ec96553_3747_1_163 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2536 g T a) (Nat.add ec96553_3747_1_1238 ec96553_3747_1_1255) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2548 g T a (ec96553_3747_1_163 g) (ec96553_3747_1_462 g) ec96553_3747_1_1238 ec96553_3747_1_1255 (ec96553_3747_1_2872 g T a)

theorem ec96553_3747_1_2901 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2536 g T a) ec96553_3747_1_160 ec96553_3747_1_786 → @Eq.{1} Real ec96553_3747_1_85 ec96553_3747_1_160 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2536 g T a) (Nat.add ec96553_3747_1_1186 ec96553_3747_1_786) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2538 g T a ec96553_3747_1_85 ec96553_3747_1_160 ec96553_3747_1_1186 ec96553_3747_1_786 (ec96553_3747_1_2882 g T a)

theorem ec96553_3747_1_2904 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2669 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 8) (ec96553_3747_1_541 g T a))) (Nat.mul (nat_lit 8) ec96553_3747_1_1503) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2712 g T a (ec96553_3747_1_541 g T a) ec96553_3747_1_1503 (nat_lit 8) (ec96553_3747_1_2865 g T a)

theorem ec96553_3747_1_2905 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2669 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec96553_3747_1_541 g T a)) (Nat.mul (nat_lit 2) ec96553_3747_1_1509) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2695 g T a (ec96553_3747_1_541 g T a) ec96553_3747_1_1509 (nat_lit 2) (ec96553_3747_1_2863 g T a)

theorem ec96553_3747_1_2910 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2669 g T a) ec96553_3747_1_217 ec96553_3747_1_929 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2669 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec96553_3747_1_541 g T a) ec96553_3747_1_217) (Nat.add ec96553_3747_1_1509 ec96553_3747_1_929) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2697 g T a (ec96553_3747_1_541 g T a) ec96553_3747_1_217 ec96553_3747_1_1509 ec96553_3747_1_929 (ec96553_3747_1_2863 g T a)

theorem ec96553_3747_1_2920 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4695638028) ec96553_3747_1_702 (ec96553_3747_1_2523 g T a)) (ec96553_3747_1_559 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_3747_1_702 ec96553_3747_1_578) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2537 g T a ec96553_3747_1_578 (ec96553_3747_1_559 g) (ec96553_3747_1_2402 g T a) (ec96553_3747_1_2883 g T a)

theorem ec96553_3747_1_2921 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4695638028) ec96553_3747_1_702 (ec96553_3747_1_2523 g T a) ec96553_3747_1_578 (ec96553_3747_1_2402 g T a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2533 g T a ec96553_3747_1_578 (ec96553_3747_1_559 g) (ec96553_3747_1_2402 g T a) (ec96553_3747_1_2883 g T a)

theorem ec96553_3747_1_2922 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4695638028) ec96553_3747_1_702 (ec96553_3747_1_2523 g T a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec96553_3747_1_559 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_3747_1_702 ec96553_3747_1_578) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2534 g T a ec96553_3747_1_578 (ec96553_3747_1_559 g) (ec96553_3747_1_2402 g T a) (ec96553_3747_1_2883 g T a)

theorem ec96553_3747_1_2935 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18782552352) ec96553_3747_1_837 (ec96553_3747_1_2660 g T a) ec96553_3747_1_755 (ec96553_3747_1_2597 g T a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2678 g T a ec96553_3747_1_755 (ec96553_3747_1_947 g T) (ec96553_3747_1_2597 g T a) (ec96553_3747_1_2860 g T a)

theorem ec96553_3747_1_2937 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18782552352) ec96553_3747_1_837 (ec96553_3747_1_2660 g T a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec96553_3747_1_947 g T)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_3747_1_837 ec96553_3747_1_755) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2668 g T a ec96553_3747_1_755 (ec96553_3747_1_947 g T) (ec96553_3747_1_2597 g T a) (ec96553_3747_1_2860 g T a)

theorem ec96553_3747_1_2938 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18782552352) ec96553_3747_1_837 (ec96553_3747_1_2660 g T a)) (ec96553_3747_1_947 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_3747_1_837 ec96553_3747_1_755) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2676 g T a ec96553_3747_1_755 (ec96553_3747_1_947 g T) (ec96553_3747_1_2597 g T a) (ec96553_3747_1_2860 g T a)

theorem ec96553_3747_1_2948 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2536 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec96553_3747_1_559 g))) ec96553_3747_1_1145 :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec96553_3747_1_2536 g T a) (ec96553_3747_1_559 g) ec96553_3747_1_1145 (ec96553_3747_1_2920 g T a)

theorem ec96553_3747_1_2950 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2536 g T a) (ec96553_3747_1_246 g) ec96553_3747_1_1779 → @Eq.{1} Real (ec96553_3747_1_559 g) (ec96553_3747_1_246 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2536 g T a) (Nat.add ec96553_3747_1_1148 ec96553_3747_1_1779) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2538 g T a (ec96553_3747_1_559 g) (ec96553_3747_1_246 g) ec96553_3747_1_1148 ec96553_3747_1_1779 (ec96553_3747_1_2922 g T a)

theorem ec96553_3747_1_2957 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4695638028) ec96553_3747_1_702 (ec96553_3747_1_2523 g T a) ec96553_3747_1_544 (ec96553_3747_1_2384 g T a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2533 g T a ec96553_3747_1_544 (ec96553_3747_1_154 T) (ec96553_3747_1_2384 g T a) (ec96553_3747_1_2921 g T a)

theorem ec96553_3747_1_2958 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4695638028) ec96553_3747_1_702 (ec96553_3747_1_2523 g T a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec96553_3747_1_154 T)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_3747_1_702 ec96553_3747_1_544) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2534 g T a ec96553_3747_1_544 (ec96553_3747_1_154 T) (ec96553_3747_1_2384 g T a) (ec96553_3747_1_2921 g T a)

theorem ec96553_3747_1_2959 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4695638028) ec96553_3747_1_702 (ec96553_3747_1_2523 g T a)) (ec96553_3747_1_154 T) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_3747_1_702 ec96553_3747_1_544) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2537 g T a ec96553_3747_1_544 (ec96553_3747_1_154 T) (ec96553_3747_1_2384 g T a) (ec96553_3747_1_2921 g T a)

theorem ec96553_3747_1_2962 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18782552352) ec96553_3747_1_837 (ec96553_3747_1_2660 g T a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec96553_3747_1_561 g T a)) (Nat.mul (nat_lit 8) ec96553_3747_1_1503) → ∀ (n : Nat), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 18782552352) ec96553_3747_1_837 (Nat.add (Nat.add ec96553_3747_1_2794 ec96553_3747_1_2799) (Nat.mul (Nat.succ n) (Nat.add (Nat.mul (nat_lit 8) ec96553_3747_1_1503) ec96553_3747_1_1524)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18782552352) ec96553_3747_1_837 (ec96553_3747_1_2660 g T a)) (Nat.add ec96553_3747_1_2794 ec96553_3747_1_2799) Bool.true → @LT.lt.{0} Real Real.instLT (ec96553_3747_1_762 g T) (ec96553_3747_1_561 g T a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 18782552352) ec96553_3747_1_837 (ec96553_3747_1_2660 g T a) (Nat.add ec96553_3747_1_2794 ec96553_3747_1_2799) (ec96553_3747_1_762 g T) (ec96553_3747_1_561 g T a) ec96553_3747_1_1524 (Nat.mul (nat_lit 8) ec96553_3747_1_1503) (ec96553_3747_1_2832 g T a)

theorem ec96553_3747_1_2967 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2536 g T a) (ec96553_3747_1_593 g) ec96553_3747_1_1089 → @Eq.{1} Real (ec96553_3747_1_593 g) (ec96553_3747_1_576 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2536 g T a) (Nat.add ec96553_3747_1_1145 ec96553_3747_1_1089) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2548 g T a (ec96553_3747_1_576 g) (ec96553_3747_1_593 g) ec96553_3747_1_1145 ec96553_3747_1_1089 (ec96553_3747_1_2948 g T a)

theorem ec96553_3747_1_2974 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2669 g T a) (ec96553_3747_1_1363 g T) ec96553_3747_1_1222 → @Eq.{1} Real (ec96553_3747_1_1363 g T) (ec96553_3747_1_947 g T) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2669 g T a) (Nat.add ec96553_3747_1_1493 ec96553_3747_1_1222) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2690 g T a (ec96553_3747_1_947 g T) (ec96553_3747_1_1363 g T) ec96553_3747_1_1493 ec96553_3747_1_1222 (ec96553_3747_1_2937 g T a)

theorem ec96553_3747_1_2979 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @LE.le.{0} Real Real.instLE (ec96553_3747_1_462 g) (ec96553_3747_1_91 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2536 g T a) (Nat.add ec96553_3747_1_1268 ec96553_3747_1_1236) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2539 g T a (ec96553_3747_1_462 g) (ec96553_3747_1_91 g) ec96553_3747_1_1268 ec96553_3747_1_1236 (ec96553_3747_1_2534 g T a ec96553_3747_1_653 (ec96553_3747_1_462 g) (ec96553_3747_1_2464 g T a) (ec96553_3747_1_2814 g T a)) (ec96553_3747_1_2537 g T a ec96553_3747_1_637 (ec96553_3747_1_91 g) (ec96553_3747_1_2454 g T a) (ec96553_3747_1_2829 g T a))

theorem ec96553_3747_1_2984 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4695638028) ec96553_3747_1_702 (ec96553_3747_1_2523 g T a) ec96553_3747_1_529 (ec96553_3747_1_2351 g T a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2533 g T a ec96553_3747_1_529 (ec96553_3747_1_593 g) (ec96553_3747_1_2351 g T a) (ec96553_3747_1_2957 g T a)

theorem ec96553_3747_1_2985 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4695638028) ec96553_3747_1_702 (ec96553_3747_1_2523 g T a)) (ec96553_3747_1_593 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_3747_1_702 ec96553_3747_1_529) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2537 g T a ec96553_3747_1_529 (ec96553_3747_1_593 g) (ec96553_3747_1_2351 g T a) (ec96553_3747_1_2957 g T a)

theorem ec96553_3747_1_2986 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4695638028) ec96553_3747_1_702 (ec96553_3747_1_2523 g T a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec96553_3747_1_593 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_3747_1_702 ec96553_3747_1_529) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2534 g T a ec96553_3747_1_529 (ec96553_3747_1_593 g) (ec96553_3747_1_2351 g T a) (ec96553_3747_1_2957 g T a)

theorem ec96553_3747_1_2994 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18782552352) ec96553_3747_1_837 (ec96553_3747_1_2660 g T a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec96553_3747_1_85) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_3747_1_837 ec96553_3747_1_720) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2668 g T a ec96553_3747_1_720 ec96553_3747_1_85 (ec96553_3747_1_2585 g T a) (ec96553_3747_1_2935 g T a)

theorem ec96553_3747_1_2997 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18782552352) ec96553_3747_1_837 (ec96553_3747_1_2660 g T a)) ec96553_3747_1_85 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_3747_1_837 ec96553_3747_1_720) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2676 g T a ec96553_3747_1_720 ec96553_3747_1_85 (ec96553_3747_1_2585 g T a) (ec96553_3747_1_2935 g T a)

theorem ec96553_3747_1_2998 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18782552352) ec96553_3747_1_837 (ec96553_3747_1_2660 g T a) ec96553_3747_1_720 (ec96553_3747_1_2585 g T a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2678 g T a ec96553_3747_1_720 ec96553_3747_1_85 (ec96553_3747_1_2585 g T a) (ec96553_3747_1_2935 g T a)

theorem ec96553_3747_1_3002 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2536 g T a) (ec96553_3747_1_713 g) ec96553_3747_1_969 → @Eq.{1} Real (ec96553_3747_1_713 g) (ec96553_3747_1_593 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2536 g T a) (Nat.add ec96553_3747_1_1100 ec96553_3747_1_969) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2548 g T a (ec96553_3747_1_593 g) (ec96553_3747_1_713 g) ec96553_3747_1_1100 ec96553_3747_1_969 (ec96553_3747_1_2986 g T a)

theorem ec96553_3747_1_3008 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4695638028) ec96553_3747_1_702 (ec96553_3747_1_2523 g T a)) ec96553_3747_1_84 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_3747_1_702 ec96553_3747_1_506) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2537 g T a ec96553_3747_1_506 ec96553_3747_1_84 (ec96553_3747_1_2340 g T a) (ec96553_3747_1_2984 g T a)

theorem ec96553_3747_1_3009 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4695638028) ec96553_3747_1_702 (ec96553_3747_1_2523 g T a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec96553_3747_1_84) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_3747_1_702 ec96553_3747_1_506) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2534 g T a ec96553_3747_1_506 ec96553_3747_1_84 (ec96553_3747_1_2340 g T a) (ec96553_3747_1_2984 g T a)

theorem ec96553_3747_1_3010 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4695638028) ec96553_3747_1_702 (ec96553_3747_1_2523 g T a) ec96553_3747_1_506 (ec96553_3747_1_2340 g T a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2533 g T a ec96553_3747_1_506 ec96553_3747_1_84 (ec96553_3747_1_2340 g T a) (ec96553_3747_1_2984 g T a)

theorem ec96553_3747_1_3024 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2669 g T a) ec96553_3747_1_160 ec96553_3747_1_1392 → @Eq.{1} Real ec96553_3747_1_85 ec96553_3747_1_160 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2669 g T a) (Nat.add ec96553_3747_1_1468 ec96553_3747_1_1392) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2699 g T a ec96553_3747_1_85 ec96553_3747_1_160 ec96553_3747_1_1468 ec96553_3747_1_1392 (ec96553_3747_1_2994 g T a)

theorem ec96553_3747_1_3029 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2536 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec96553_3747_1_84)) (Nat.mul (nat_lit 10) ec96553_3747_1_1060) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2545 g T a ec96553_3747_1_84 ec96553_3747_1_1060 (nat_lit 10) (ec96553_3747_1_3009 g T a)

theorem ec96553_3747_1_3030 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2536 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec96553_3747_1_84) (Nat.mul (nat_lit 256) ec96553_3747_1_1068) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2541 g T a ec96553_3747_1_84 ec96553_3747_1_1068 (nat_lit 256) (ec96553_3747_1_3008 g T a)

theorem ec96553_3747_1_3031 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @Eq.{1} Real (ec96553_3747_1_462 g) (ec96553_3747_1_163 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2536 g T a) (Nat.add ec96553_3747_1_1238 ec96553_3747_1_1255) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2893 g T a (ec96553_3747_1_2537 g T a ec96553_3747_1_653 (ec96553_3747_1_462 g) (ec96553_3747_1_2464 g T a) (ec96553_3747_1_2814 g T a))

theorem ec96553_3747_1_3032 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2536 g T a) (Nat.add ec96553_3747_1_1238 ec96553_3747_1_1255) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_3031 g T a (ec96553_3747_1_368 g)

theorem ec96553_3747_1_3034 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4695638028) ec96553_3747_1_702 (ec96553_3747_1_2523 g T a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec96553_3747_1_93) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_3747_1_702 ec96553_3747_1_483) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2534 g T a ec96553_3747_1_483 ec96553_3747_1_93 (ec96553_3747_1_2312 g T a) (ec96553_3747_1_3010 g T a)

theorem ec96553_3747_1_3035 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4695638028) ec96553_3747_1_702 (ec96553_3747_1_2523 g T a)) ec96553_3747_1_93 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_3747_1_702 ec96553_3747_1_483) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2537 g T a ec96553_3747_1_483 ec96553_3747_1_93 (ec96553_3747_1_2312 g T a) (ec96553_3747_1_3010 g T a)

theorem ec96553_3747_1_3036 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4695638028) ec96553_3747_1_702 (ec96553_3747_1_2523 g T a) ec96553_3747_1_483 (ec96553_3747_1_2312 g T a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2533 g T a ec96553_3747_1_483 ec96553_3747_1_93 (ec96553_3747_1_2312 g T a) (ec96553_3747_1_3010 g T a)

theorem ec96553_3747_1_3040 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18782552352) ec96553_3747_1_837 (ec96553_3747_1_2660 g T a) ec96553_3747_1_706 (ec96553_3747_1_2556 g T a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2678 g T a ec96553_3747_1_706 (ec96553_3747_1_559 g) (ec96553_3747_1_2556 g T a) (ec96553_3747_1_2998 g T a)

theorem ec96553_3747_1_3046 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18782552352) ec96553_3747_1_837 (ec96553_3747_1_2660 g T a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec96553_3747_1_559 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_3747_1_837 ec96553_3747_1_706) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2668 g T a ec96553_3747_1_706 (ec96553_3747_1_559 g) (ec96553_3747_1_2556 g T a) (ec96553_3747_1_2998 g T a)

theorem ec96553_3747_1_3048 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18782552352) ec96553_3747_1_837 (ec96553_3747_1_2660 g T a)) (ec96553_3747_1_559 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_3747_1_837 ec96553_3747_1_706) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2676 g T a ec96553_3747_1_706 (ec96553_3747_1_559 g) (ec96553_3747_1_2556 g T a) (ec96553_3747_1_2998 g T a)

theorem ec96553_3747_1_3054 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2536 g T a) ec96553_3747_1_93 ec96553_3747_1_1046 → @Eq.{1} Real ec96553_3747_1_93 ec96553_3747_1_142 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2536 g T a) (Nat.add ec96553_3747_1_1110 ec96553_3747_1_1046) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2548 g T a ec96553_3747_1_142 ec96553_3747_1_93 ec96553_3747_1_1110 ec96553_3747_1_1046 (ec96553_3747_1_3029 g T a)

theorem ec96553_3747_1_3055 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2536 g T a) (Nat.mul (Nat.succ (nat_lit 131071)) ec96553_3747_1_1831) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2543 g T a ec96553_3747_1_1831 Bool.false (nat_lit 131071) (ec96553_3747_1_3032 g T a)

theorem ec96553_3747_1_3063 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4695638028) ec96553_3747_1_702 (ec96553_3747_1_2523 g T a) ec96553_3747_1_463 (ec96553_3747_1_2289 g T a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2533 g T a ec96553_3747_1_463 ec96553_3747_1_98 (ec96553_3747_1_2289 g T a) (ec96553_3747_1_3036 g T a)

theorem ec96553_3747_1_3064 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4695638028) ec96553_3747_1_702 (ec96553_3747_1_2523 g T a)) ec96553_3747_1_98 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_3747_1_702 ec96553_3747_1_463) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2537 g T a ec96553_3747_1_463 ec96553_3747_1_98 (ec96553_3747_1_2289 g T a) (ec96553_3747_1_3036 g T a)

theorem ec96553_3747_1_3065 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4695638028) ec96553_3747_1_702 (ec96553_3747_1_2523 g T a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec96553_3747_1_98) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_3747_1_702 ec96553_3747_1_463) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2534 g T a ec96553_3747_1_463 ec96553_3747_1_98 (ec96553_3747_1_2289 g T a) (ec96553_3747_1_3036 g T a)

theorem ec96553_3747_1_3076 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2536 g T a) ec96553_3747_1_1528 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2536 g T a) (Nat.add ec96553_3747_1_1848 ec96553_3747_1_1528) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2546 g T a ec96553_3747_1_1848 ec96553_3747_1_1528 Bool.false Bool.false (ec96553_3747_1_3055 g T a)

theorem ec96553_3747_1_3077 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2669 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec96553_3747_1_559 g))) ec96553_3747_1_1462 :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec96553_3747_1_2669 g T a) (ec96553_3747_1_559 g) ec96553_3747_1_1462 (ec96553_3747_1_3048 g T a)

theorem ec96553_3747_1_3081 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2669 g T a) (ec96553_3747_1_246 g) ec96553_3747_1_1942 → @Eq.{1} Real (ec96553_3747_1_559 g) (ec96553_3747_1_246 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2669 g T a) (Nat.add ec96553_3747_1_1459 ec96553_3747_1_1942) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2699 g T a (ec96553_3747_1_559 g) (ec96553_3747_1_246 g) ec96553_3747_1_1459 ec96553_3747_1_1942 (ec96553_3747_1_3046 g T a)

theorem ec96553_3747_1_3086 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2536 g T a) ec96553_3747_1_638 ec96553_3747_1_923 → @Eq.{1} Real ec96553_3747_1_638 ec96553_3747_1_98 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2536 g T a) (Nat.add ec96553_3747_1_998 ec96553_3747_1_923) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2548 g T a ec96553_3747_1_98 ec96553_3747_1_638 ec96553_3747_1_998 ec96553_3747_1_923 (ec96553_3747_1_3065 g T a)

theorem ec96553_3747_1_3087 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4695638028) ec96553_3747_1_702 (ec96553_3747_1_2523 g T a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec96553_3747_1_713 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_3747_1_702 ec96553_3747_1_441) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2534 g T a ec96553_3747_1_441 (ec96553_3747_1_713 g) (ec96553_3747_1_2251 g T a) (ec96553_3747_1_3063 g T a)

theorem ec96553_3747_1_3088 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4695638028) ec96553_3747_1_702 (ec96553_3747_1_2523 g T a) ec96553_3747_1_441 (ec96553_3747_1_2251 g T a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2533 g T a ec96553_3747_1_441 (ec96553_3747_1_713 g) (ec96553_3747_1_2251 g T a) (ec96553_3747_1_3063 g T a)

theorem ec96553_3747_1_3089 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4695638028) ec96553_3747_1_702 (ec96553_3747_1_2523 g T a)) (ec96553_3747_1_713 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_3747_1_702 ec96553_3747_1_441) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2537 g T a ec96553_3747_1_441 (ec96553_3747_1_713 g) (ec96553_3747_1_2251 g T a) (ec96553_3747_1_3063 g T a)

theorem ec96553_3747_1_3098 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18782552352) ec96553_3747_1_837 (ec96553_3747_1_2660 g T a) ec96553_3747_1_695 (ec96553_3747_1_2529 g T a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2678 g T a ec96553_3747_1_695 (ec96553_3747_1_593 g) (ec96553_3747_1_2529 g T a) (ec96553_3747_1_3040 g T a)

theorem ec96553_3747_1_3099 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18782552352) ec96553_3747_1_837 (ec96553_3747_1_2660 g T a)) (ec96553_3747_1_593 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_3747_1_837 ec96553_3747_1_695) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2676 g T a ec96553_3747_1_695 (ec96553_3747_1_593 g) (ec96553_3747_1_2529 g T a) (ec96553_3747_1_3040 g T a)

theorem ec96553_3747_1_3101 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18782552352) ec96553_3747_1_837 (ec96553_3747_1_2660 g T a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec96553_3747_1_593 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_3747_1_837 ec96553_3747_1_695) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2668 g T a ec96553_3747_1_695 (ec96553_3747_1_593 g) (ec96553_3747_1_2529 g T a) (ec96553_3747_1_3040 g T a)

theorem ec96553_3747_1_3112 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2536 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec96553_3747_1_83 g) ec96553_3747_1_85) (Nat.add ec96553_3747_1_1206 ec96553_3747_1_1168) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2875 g T a (ec96553_3747_1_2884 g T a)

theorem ec96553_3747_1_3117 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2669 g T a) (ec96553_3747_1_593 g) ec96553_3747_1_1434 → @Eq.{1} Real (ec96553_3747_1_593 g) (ec96553_3747_1_576 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2669 g T a) (Nat.add ec96553_3747_1_1462 ec96553_3747_1_1434) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2690 g T a (ec96553_3747_1_576 g) (ec96553_3747_1_593 g) ec96553_3747_1_1462 ec96553_3747_1_1434 (ec96553_3747_1_3077 g T a)

theorem ec96553_3747_1_3118 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4695638028) ec96553_3747_1_702 (ec96553_3747_1_2523 g T a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec96553_3747_1_638) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_3747_1_702 ec96553_3747_1_406) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2534 g T a ec96553_3747_1_406 ec96553_3747_1_638 (ec96553_3747_1_2166 g T a) (ec96553_3747_1_3088 g T a)

theorem ec96553_3747_1_3119 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4695638028) ec96553_3747_1_702 (ec96553_3747_1_2523 g T a)) ec96553_3747_1_638 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_3747_1_702 ec96553_3747_1_406) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2537 g T a ec96553_3747_1_406 ec96553_3747_1_638 (ec96553_3747_1_2166 g T a) (ec96553_3747_1_3088 g T a)

theorem ec96553_3747_1_3120 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4695638028) ec96553_3747_1_702 (ec96553_3747_1_2523 g T a) ec96553_3747_1_406 (ec96553_3747_1_2166 g T a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2533 g T a ec96553_3747_1_406 ec96553_3747_1_638 (ec96553_3747_1_2166 g T a) (ec96553_3747_1_3088 g T a)

theorem ec96553_3747_1_3131 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @Eq.{1} Real (ec96553_3747_1_947 g T) (ec96553_3747_1_762 g T) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2669 g T a) (Nat.add ec96553_3747_1_1514 ec96553_3747_1_1482) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2852 g T a (ec96553_3747_1_2938 g T a)

theorem ec96553_3747_1_3138 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2669 g T a) (ec96553_3747_1_713 g) ec96553_3747_1_1419 → @Eq.{1} Real (ec96553_3747_1_713 g) (ec96553_3747_1_593 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2669 g T a) (Nat.add ec96553_3747_1_1441 ec96553_3747_1_1419) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2690 g T a (ec96553_3747_1_593 g) (ec96553_3747_1_713 g) ec96553_3747_1_1441 ec96553_3747_1_1419 (ec96553_3747_1_3101 g T a)

theorem ec96553_3747_1_3146 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2536 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec96553_3747_1_91 g) (ec96553_3747_1_154 T))) (Nat.add ec96553_3747_1_1235 ec96553_3747_1_1128) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2841 g T a (ec96553_3747_1_2958 g T a)

theorem ec96553_3747_1_3151 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2536 g T a) (ec96553_3747_1_83 g) ec96553_3747_1_1206 → @LE.le.{0} Real Real.instLE ec96553_3747_1_638 (ec96553_3747_1_83 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2536 g T a) (Nat.add ec96553_3747_1_940 ec96553_3747_1_1206) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2539 g T a ec96553_3747_1_638 (ec96553_3747_1_83 g) ec96553_3747_1_940 ec96553_3747_1_1206 (ec96553_3747_1_3118 g T a)

theorem ec96553_3747_1_3155 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4695638028) ec96553_3747_1_702 (ec96553_3747_1_2523 g T a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec96553_3747_1_781 g T)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_3747_1_702 ec96553_3747_1_397) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2534 g T a ec96553_3747_1_397 (ec96553_3747_1_781 g T) (ec96553_3747_1_1973 g T a) (ec96553_3747_1_3120 g T a)

theorem ec96553_3747_1_3156 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4695638028) ec96553_3747_1_702 (ec96553_3747_1_2523 g T a) ec96553_3747_1_397 (ec96553_3747_1_1973 g T a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2533 g T a ec96553_3747_1_397 (ec96553_3747_1_781 g T) (ec96553_3747_1_1973 g T a) (ec96553_3747_1_3120 g T a)

theorem ec96553_3747_1_3157 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4695638028) ec96553_3747_1_702 (ec96553_3747_1_2523 g T a)) (ec96553_3747_1_781 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_3747_1_702 ec96553_3747_1_397) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2537 g T a ec96553_3747_1_397 (ec96553_3747_1_781 g T) (ec96553_3747_1_1973 g T a) (ec96553_3747_1_3120 g T a)

theorem ec96553_3747_1_3162 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18782552352) ec96553_3747_1_837 (ec96553_3747_1_2660 g T a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec96553_3747_1_713 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_3747_1_837 ec96553_3747_1_672) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2668 g T a ec96553_3747_1_672 (ec96553_3747_1_713 g) (ec96553_3747_1_2514 g T a) (ec96553_3747_1_3098 g T a)

theorem ec96553_3747_1_3163 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18782552352) ec96553_3747_1_837 (ec96553_3747_1_2660 g T a)) (ec96553_3747_1_713 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_3747_1_837 ec96553_3747_1_672) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2676 g T a ec96553_3747_1_672 (ec96553_3747_1_713 g) (ec96553_3747_1_2514 g T a) (ec96553_3747_1_3098 g T a)

theorem ec96553_3747_1_3168 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18782552352) ec96553_3747_1_837 (ec96553_3747_1_2660 g T a) ec96553_3747_1_672 (ec96553_3747_1_2514 g T a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2678 g T a ec96553_3747_1_672 (ec96553_3747_1_713 g) (ec96553_3747_1_2514 g T a) (ec96553_3747_1_3098 g T a)

theorem ec96553_3747_1_3173 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2536 g T a) (ec96553_3747_1_395 g T) ec96553_3747_1_735 → @Eq.{1} Real (ec96553_3747_1_395 g T) (ec96553_3747_1_294 g T) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2536 g T a) (Nat.add ec96553_3747_1_1764 ec96553_3747_1_735) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2548 g T a (ec96553_3747_1_294 g T) (ec96553_3747_1_395 g T) ec96553_3747_1_1764 ec96553_3747_1_735 (ec96553_3747_1_3146 g T a)

theorem ec96553_3747_1_3186 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4695638028) ec96553_3747_1_702 (ec96553_3747_1_2523 g T a)) (ec96553_3747_1_800 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_3747_1_702 ec96553_3747_1_353) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2537 g T a ec96553_3747_1_353 (ec96553_3747_1_800 g T a) (ec96553_3747_1_1634 g T a) (ec96553_3747_1_3156 g T a)

theorem ec96553_3747_1_3187 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4695638028) ec96553_3747_1_702 (ec96553_3747_1_2523 g T a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec96553_3747_1_800 g T a)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_3747_1_702 ec96553_3747_1_353) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2534 g T a ec96553_3747_1_353 (ec96553_3747_1_800 g T a) (ec96553_3747_1_1634 g T a) (ec96553_3747_1_3156 g T a)

theorem ec96553_3747_1_3188 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4695638028) ec96553_3747_1_702 (ec96553_3747_1_2523 g T a) ec96553_3747_1_353 (ec96553_3747_1_1634 g T a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2533 g T a ec96553_3747_1_353 (ec96553_3747_1_800 g T a) (ec96553_3747_1_1634 g T a) (ec96553_3747_1_3156 g T a)

theorem ec96553_3747_1_3189 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2536 g T a) (ec96553_3747_1_799 g T a) ec96553_3747_1_1558 → @LT.lt.{0} Real Real.instLT (ec96553_3747_1_781 g T) (ec96553_3747_1_799 g T a) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2536 g T a) (Nat.add ec96553_3747_1_899 ec96553_3747_1_1558) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2544 g T a (ec96553_3747_1_781 g T) (ec96553_3747_1_799 g T a) ec96553_3747_1_899 ec96553_3747_1_1558 (ec96553_3747_1_3155 g T a)

theorem ec96553_3747_1_3197 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4695638028) ec96553_3747_1_702 (ec96553_3747_1_2523 g T a) ec96553_3747_1_286 (ec96553_3747_1_1430 g T a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2533 g T a ec96553_3747_1_286 ec96553_3747_1_468 (ec96553_3747_1_1430 g T a) (ec96553_3747_1_3188 g T a)

theorem ec96553_3747_1_3198 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4695638028) ec96553_3747_1_702 (ec96553_3747_1_2523 g T a)) ec96553_3747_1_468 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_3747_1_702 ec96553_3747_1_286) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2537 g T a ec96553_3747_1_286 ec96553_3747_1_468 (ec96553_3747_1_1430 g T a) (ec96553_3747_1_3188 g T a)

theorem ec96553_3747_1_3199 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4695638028) ec96553_3747_1_702 (ec96553_3747_1_2523 g T a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec96553_3747_1_468) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_3747_1_702 ec96553_3747_1_286) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2534 g T a ec96553_3747_1_286 ec96553_3747_1_468 (ec96553_3747_1_1430 g T a) (ec96553_3747_1_3188 g T a)

theorem ec96553_3747_1_3209 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18782552352) ec96553_3747_1_837 (ec96553_3747_1_2660 g T a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec96553_3747_1_800 g T a)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_3747_1_837 ec96553_3747_1_654) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2668 g T a ec96553_3747_1_654 (ec96553_3747_1_800 g T a) (ec96553_3747_1_2491 g T a) (ec96553_3747_1_3168 g T a)

theorem ec96553_3747_1_3212 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18782552352) ec96553_3747_1_837 (ec96553_3747_1_2660 g T a) ec96553_3747_1_654 (ec96553_3747_1_2491 g T a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2678 g T a ec96553_3747_1_654 (ec96553_3747_1_800 g T a) (ec96553_3747_1_2491 g T a) (ec96553_3747_1_3168 g T a)

theorem ec96553_3747_1_3216 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18782552352) ec96553_3747_1_837 (ec96553_3747_1_2660 g T a)) (ec96553_3747_1_800 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_3747_1_837 ec96553_3747_1_654) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2676 g T a ec96553_3747_1_654 (ec96553_3747_1_800 g T a) (ec96553_3747_1_2491 g T a) (ec96553_3747_1_3168 g T a)

theorem ec96553_3747_1_3222 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) (n : Nat), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 18782552352) ec96553_3747_1_837 (Nat.add (Nat.add ec96553_3747_1_2794 ec96553_3747_1_2799) (Nat.mul (Nat.succ n) (Nat.add (Nat.mul (nat_lit 8) ec96553_3747_1_1503) ec96553_3747_1_1524)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18782552352) ec96553_3747_1_837 (ec96553_3747_1_2660 g T a)) (Nat.add ec96553_3747_1_2794 ec96553_3747_1_2799) Bool.true → @LT.lt.{0} Real Real.instLT (ec96553_3747_1_762 g T) (ec96553_3747_1_561 g T a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2962 g T a (ec96553_3747_1_2904 g T a)

theorem ec96553_3747_1_3223 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 18782552352) ec96553_3747_1_837 (Nat.add (Nat.add ec96553_3747_1_2794 ec96553_3747_1_2799) (Nat.mul (Nat.succ (nat_lit 2)) (Nat.add (Nat.mul (nat_lit 8) ec96553_3747_1_1503) ec96553_3747_1_1524)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18782552352) ec96553_3747_1_837 (ec96553_3747_1_2660 g T a)) (Nat.add ec96553_3747_1_2794 ec96553_3747_1_2799) Bool.true → @LT.lt.{0} Real Real.instLT (ec96553_3747_1_762 g T) (ec96553_3747_1_561 g T a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_3222 g T a (nat_lit 2)

theorem ec96553_3747_1_3224 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18782552352) ec96553_3747_1_837 (ec96553_3747_1_2660 g T a)) (Nat.add ec96553_3747_1_2794 ec96553_3747_1_2799) Bool.true → @LT.lt.{0} Real Real.instLT (ec96553_3747_1_762 g T) (ec96553_3747_1_561 g T a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_3223 g T a (@Eq.refl.{1} Bool Bool.true)

theorem ec96553_3747_1_3225 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2536 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) ec96553_3747_1_468) (Nat.mul (nat_lit 3) ec96553_3747_1_845) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2541 g T a ec96553_3747_1_468 ec96553_3747_1_845 (nat_lit 3) (ec96553_3747_1_3198 g T a)

theorem ec96553_3747_1_3226 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2536 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec96553_3747_1_468)) (Nat.mul (nat_lit 594) ec96553_3747_1_841) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2545 g T a ec96553_3747_1_468 ec96553_3747_1_841 (nat_lit 594) (ec96553_3747_1_3199 g T a)

theorem ec96553_3747_1_3227 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4695638028) ec96553_3747_1_702 (ec96553_3747_1_2523 g T a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec96553_3747_1_558 g T a)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_3747_1_702 ec96553_3747_1_249) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2534 g T a ec96553_3747_1_249 (ec96553_3747_1_558 g T a) (ec96553_3747_1_870 g T) (ec96553_3747_1_3197 g T a)

theorem ec96553_3747_1_3228 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4695638028) ec96553_3747_1_702 (ec96553_3747_1_2523 g T a) ec96553_3747_1_249 (ec96553_3747_1_870 g T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2533 g T a ec96553_3747_1_249 (ec96553_3747_1_558 g T a) (ec96553_3747_1_870 g T) (ec96553_3747_1_3197 g T a)

theorem ec96553_3747_1_3229 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4695638028) ec96553_3747_1_702 (ec96553_3747_1_2523 g T a)) (ec96553_3747_1_558 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_3747_1_702 ec96553_3747_1_249) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2537 g T a ec96553_3747_1_249 (ec96553_3747_1_558 g T a) (ec96553_3747_1_870 g T) (ec96553_3747_1_3197 g T a)

theorem ec96553_3747_1_3233 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2536 g T a) ec96553_3747_1_89 ec96553_3747_1_761 → @Eq.{1} Real ec96553_3747_1_89 ec96553_3747_1_468 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2536 g T a) (Nat.add ec96553_3747_1_841 ec96553_3747_1_761) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2548 g T a ec96553_3747_1_468 ec96553_3747_1_89 ec96553_3747_1_841 ec96553_3747_1_761 (ec96553_3747_1_3199 g T a)

theorem ec96553_3747_1_3242 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @Eq.{1} Real (ec96553_3747_1_979 g T) (ec96553_3747_1_781 g T) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2536 g T a) (Nat.add ec96553_3747_1_1320 ec96553_3747_1_901) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2538 g T a (ec96553_3747_1_979 g T) (ec96553_3747_1_781 g T) ec96553_3747_1_1320 ec96553_3747_1_901 (ec96553_3747_1_2534 g T a ec96553_3747_1_687 (ec96553_3747_1_979 g T) (ec96553_3747_1_2500 g T a) (ec96553_3747_1_2535 g T a)) (ec96553_3747_1_3157 g T a)

theorem ec96553_3747_1_3246 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4695638028) ec96553_3747_1_702 (ec96553_3747_1_2523 g T a) ec96553_3747_1_195 (ec96553_3747_1_680 g T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2533 g T a ec96553_3747_1_195 ec96553_3747_1_226 (ec96553_3747_1_680 g T) (ec96553_3747_1_3228 g T a)

theorem ec96553_3747_1_3247 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4695638028) ec96553_3747_1_702 (ec96553_3747_1_2523 g T a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec96553_3747_1_226) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_3747_1_702 ec96553_3747_1_195) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2534 g T a ec96553_3747_1_195 ec96553_3747_1_226 (ec96553_3747_1_680 g T) (ec96553_3747_1_3228 g T a)

theorem ec96553_3747_1_3248 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4695638028) ec96553_3747_1_702 (ec96553_3747_1_2523 g T a)) ec96553_3747_1_226 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_3747_1_702 ec96553_3747_1_195) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2537 g T a ec96553_3747_1_195 ec96553_3747_1_226 (ec96553_3747_1_680 g T) (ec96553_3747_1_3228 g T a)

theorem ec96553_3747_1_3249 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2536 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec96553_3747_1_558 g T a))) (Nat.mul (nat_lit 65536) ec96553_3747_1_825) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2545 g T a (ec96553_3747_1_558 g T a) ec96553_3747_1_825 (nat_lit 65536) (ec96553_3747_1_3227 g T a)

theorem ec96553_3747_1_3250 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2536 g T a) ec96553_3747_1_148 ec96553_3747_1_1090 → @LE.le.{0} Real Real.instLE ec96553_3747_1_485 ec96553_3747_1_148 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2536 g T a) (Nat.add ec96553_3747_1_865 ec96553_3747_1_1090) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2539 g T a ec96553_3747_1_485 ec96553_3747_1_148 ec96553_3747_1_865 ec96553_3747_1_1090 (ec96553_3747_1_3226 g T a)

theorem ec96553_3747_1_3251 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2536 g T a) ec96553_3747_1_489 ec96553_3747_1_880 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2536 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec96553_3747_1_558 g T a) ec96553_3747_1_489) (Nat.add ec96553_3747_1_805 ec96553_3747_1_880) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2542 g T a (ec96553_3747_1_558 g T a) ec96553_3747_1_489 ec96553_3747_1_805 ec96553_3747_1_880 (ec96553_3747_1_3229 g T a)

theorem ec96553_3747_1_3256 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2669 g T a) ec96553_3747_1_164 ec96553_3747_1_906 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2669 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec96553_3747_1_800 g T a) ec96553_3747_1_164) (Nat.add ec96553_3747_1_1391 ec96553_3747_1_906) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2697 g T a (ec96553_3747_1_800 g T a) ec96553_3747_1_164 ec96553_3747_1_1391 ec96553_3747_1_906 (ec96553_3747_1_3216 g T a)

theorem ec96553_3747_1_3258 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2669 g T a) (ec96553_3747_1_557 g T a) ec96553_3747_1_1517 → @Eq.{1} Real (ec96553_3747_1_800 g T a) (ec96553_3747_1_557 g T a) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2669 g T a) (Nat.add ec96553_3747_1_1407 ec96553_3747_1_1517) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2699 g T a (ec96553_3747_1_800 g T a) (ec96553_3747_1_557 g T a) ec96553_3747_1_1407 ec96553_3747_1_1517 (ec96553_3747_1_3209 g T a)

theorem ec96553_3747_1_3269 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18782552352) ec96553_3747_1_837 (ec96553_3747_1_2660 g T a) ec96553_3747_1_627 (ec96553_3747_1_2474 g T a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2678 g T a ec96553_3747_1_627 ec96553_3747_1_89 (ec96553_3747_1_2474 g T a) (ec96553_3747_1_3212 g T a)

theorem ec96553_3747_1_3271 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18782552352) ec96553_3747_1_837 (ec96553_3747_1_2660 g T a)) ec96553_3747_1_89 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_3747_1_837 ec96553_3747_1_627) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2676 g T a ec96553_3747_1_627 ec96553_3747_1_89 (ec96553_3747_1_2474 g T a) (ec96553_3747_1_3212 g T a)

theorem ec96553_3747_1_3275 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18782552352) ec96553_3747_1_837 (ec96553_3747_1_2660 g T a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec96553_3747_1_89) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_3747_1_837 ec96553_3747_1_627) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2668 g T a ec96553_3747_1_627 ec96553_3747_1_89 (ec96553_3747_1_2474 g T a) (ec96553_3747_1_3212 g T a)

theorem ec96553_3747_1_3277 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4695638028) ec96553_3747_1_702 (ec96553_3747_1_2523 g T a) ec96553_3747_1_133 (ec96553_3747_1_579 g T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2533 g T a ec96553_3747_1_133 ec96553_3747_1_89 (ec96553_3747_1_579 g T) (ec96553_3747_1_3246 g T a)

theorem ec96553_3747_1_3278 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4695638028) ec96553_3747_1_702 (ec96553_3747_1_2523 g T a)) ec96553_3747_1_89 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_3747_1_702 ec96553_3747_1_133) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2537 g T a ec96553_3747_1_133 ec96553_3747_1_89 (ec96553_3747_1_579 g T) (ec96553_3747_1_3246 g T a)

theorem ec96553_3747_1_3279 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4695638028) ec96553_3747_1_702 (ec96553_3747_1_2523 g T a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec96553_3747_1_89) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_3747_1_702 ec96553_3747_1_133) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2534 g T a ec96553_3747_1_133 ec96553_3747_1_89 (ec96553_3747_1_579 g T) (ec96553_3747_1_3246 g T a)

theorem ec96553_3747_1_3280 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2536 g T a) (ec96553_3747_1_154 T) ec96553_3747_1_1140 → @LE.le.{0} Real Real.instLE ec96553_3747_1_226 (ec96553_3747_1_154 T) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2536 g T a) (Nat.add ec96553_3747_1_791 ec96553_3747_1_1140) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2539 g T a ec96553_3747_1_226 (ec96553_3747_1_154 T) ec96553_3747_1_791 ec96553_3747_1_1140 (ec96553_3747_1_3247 g T a)

theorem ec96553_3747_1_3285 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2536 g T a) (ec96553_3747_1_629 g T a) ec96553_3747_1_1661 → @LT.lt.{0} Real Real.instLT (ec96553_3747_1_584 g T a) (ec96553_3747_1_629 g T a) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2536 g T a) (Nat.add ec96553_3747_1_842 ec96553_3747_1_1661) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2544 g T a (ec96553_3747_1_584 g T a) (ec96553_3747_1_629 g T a) ec96553_3747_1_842 ec96553_3747_1_1661 (ec96553_3747_1_3249 g T a)

theorem ec96553_3747_1_3295 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) (n : Nat), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 4695638028) ec96553_3747_1_702 (Nat.add (Nat.add ec96553_3747_1_2611 ec96553_3747_1_2736) (Nat.mul (Nat.succ n) (Nat.add (ec96553_3747_1_715 ec96553_3747_1_353) (nat_lit 0))))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4695638028) ec96553_3747_1_702 (ec96553_3747_1_2523 g T a)) (Nat.add ec96553_3747_1_2611 ec96553_3747_1_2736) Bool.true → @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec96553_3747_1_800 g T a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 4695638028) ec96553_3747_1_702 (ec96553_3747_1_2523 g T a) (Nat.add ec96553_3747_1_2611 ec96553_3747_1_2736) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec96553_3747_1_800 g T a) (nat_lit 0) (ec96553_3747_1_715 ec96553_3747_1_353) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec96553_3747_1_2536 g T a)) (ec96553_3747_1_3187 g T a)

theorem ec96553_3747_1_3296 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 4695638028) ec96553_3747_1_702 (Nat.add (Nat.add ec96553_3747_1_2611 ec96553_3747_1_2736) (Nat.mul (Nat.succ (nat_lit 0)) (Nat.add (ec96553_3747_1_715 ec96553_3747_1_353) (nat_lit 0))))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4695638028) ec96553_3747_1_702 (ec96553_3747_1_2523 g T a)) (Nat.add ec96553_3747_1_2611 ec96553_3747_1_2736) Bool.true → @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec96553_3747_1_800 g T a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_3295 g T a (nat_lit 0)

theorem ec96553_3747_1_3297 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4695638028) ec96553_3747_1_702 (ec96553_3747_1_2523 g T a)) (Nat.add ec96553_3747_1_2611 ec96553_3747_1_2736) Bool.true → @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec96553_3747_1_800 g T a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_3296 g T a (@Eq.refl.{1} Bool Bool.true)

theorem ec96553_3747_1_3299 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @Eq.{1} Real ec96553_3747_1_226 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2536 g T a) (Nat.add (nat_lit 0) ec96553_3747_1_795) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2548 g T a OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec96553_3747_1_226 (nat_lit 0) ec96553_3747_1_795 (ec96553_3747_1_2540 g T a) (ec96553_3747_1_3248 g T a)

theorem ec96553_3747_1_3300 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2536 g T a) (Nat.add (nat_lit 0) ec96553_3747_1_795) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_3299 g T a (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule Bool.true)

theorem ec96553_3747_1_3301 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4695638028) ec96553_3747_1_702 (ec96553_3747_1_2523 g T a)) ec96553_3747_1_164 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_3747_1_702 ec96553_3747_1_60) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2537 g T a ec96553_3747_1_60 ec96553_3747_1_164 (ec96553_3747_1_451 g T) (ec96553_3747_1_3277 g T a)

theorem ec96553_3747_1_3302 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4695638028) ec96553_3747_1_702 (ec96553_3747_1_2523 g T a) ec96553_3747_1_60 (ec96553_3747_1_451 g T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2533 g T a ec96553_3747_1_60 ec96553_3747_1_164 (ec96553_3747_1_451 g T) (ec96553_3747_1_3277 g T a)

theorem ec96553_3747_1_3303 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4695638028) ec96553_3747_1_702 (ec96553_3747_1_2523 g T a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec96553_3747_1_164) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_3747_1_702 ec96553_3747_1_60) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2534 g T a ec96553_3747_1_60 ec96553_3747_1_164 (ec96553_3747_1_451 g T) (ec96553_3747_1_3277 g T a)

theorem ec96553_3747_1_3304 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2536 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec96553_3747_1_89)) (Nat.mul (nat_lit 10) ec96553_3747_1_774) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2545 g T a ec96553_3747_1_89 ec96553_3747_1_774 (nat_lit 10) (ec96553_3747_1_3279 g T a)

theorem ec96553_3747_1_3305 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2536 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec96553_3747_1_89) (Nat.mul (nat_lit 2) ec96553_3747_1_761) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2541 g T a ec96553_3747_1_89 ec96553_3747_1_761 (nat_lit 2) (ec96553_3747_1_3278 g T a)

theorem ec96553_3747_1_3314 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2669 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec96553_3747_1_89)) (Nat.mul (nat_lit 10) ec96553_3747_1_1383) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2712 g T a ec96553_3747_1_89 ec96553_3747_1_1383 (nat_lit 10) (ec96553_3747_1_3275 g T a)

theorem ec96553_3747_1_3316 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2669 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec96553_3747_1_89) (Nat.mul (nat_lit 2) ec96553_3747_1_1372) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2695 g T a ec96553_3747_1_89 ec96553_3747_1_1372 (nat_lit 2) (ec96553_3747_1_3271 g T a)

theorem ec96553_3747_1_3321 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @Eq.{1} Real (ec96553_3747_1_593 g) (ec96553_3747_1_576 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2536 g T a) (Nat.add ec96553_3747_1_1145 ec96553_3747_1_1089) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2967 g T a (ec96553_3747_1_2985 g T a)

theorem ec96553_3747_1_3325 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2536 g T a) (Nat.add ec96553_3747_1_1145 ec96553_3747_1_1089) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_3321 g T a (ec96553_3747_1_563 g)

theorem ec96553_3747_1_3326 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4695638028) ec96553_3747_1_702 (ec96553_3747_1_2523 g T a)) (ec96553_3747_1_395 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_3747_1_702 (nat_lit 1)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2537 g T a (nat_lit 1) (ec96553_3747_1_395 g T) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4695638028)) (ec96553_3747_1_3302 g T a)

theorem ec96553_3747_1_3327 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4695638028) ec96553_3747_1_702 (ec96553_3747_1_2523 g T a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec96553_3747_1_395 g T)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_3747_1_702 (nat_lit 1)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2534 g T a (nat_lit 1) (ec96553_3747_1_395 g T) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4695638028)) (ec96553_3747_1_3302 g T a)

theorem ec96553_3747_1_3329 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2536 g T a) (Nat.mul (Nat.succ (nat_lit 131071)) ec96553_3747_1_820) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2543 g T a ec96553_3747_1_820 Bool.false (nat_lit 131071) (ec96553_3747_1_3300 g T a)

theorem ec96553_3747_1_3330 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2536 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec96553_3747_1_164) (Nat.mul (nat_lit 1048576) ec96553_3747_1_749) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2541 g T a ec96553_3747_1_164 ec96553_3747_1_749 (nat_lit 1048576) (ec96553_3747_1_3301 g T a)

theorem ec96553_3747_1_3334 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2536 g T a) ec96553_3747_1_468 ec96553_3747_1_845 → @Eq.{1} Real ec96553_3747_1_468 ec96553_3747_1_164 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2536 g T a) (Nat.add ec96553_3747_1_747 ec96553_3747_1_845) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2548 g T a ec96553_3747_1_164 ec96553_3747_1_468 ec96553_3747_1_747 ec96553_3747_1_845 (ec96553_3747_1_3303 g T a)

theorem ec96553_3747_1_3338 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2536 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec96553_3747_1_93) ec96553_3747_1_1039 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2536 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec96553_3747_1_162 ec96553_3747_1_93)) (Nat.add ec96553_3747_1_797 ec96553_3747_1_1039) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2547 g T a ec96553_3747_1_162 ec96553_3747_1_93 ec96553_3747_1_797 ec96553_3747_1_1039 (ec96553_3747_1_3304 g T a)

theorem ec96553_3747_1_3345 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18782552352) ec96553_3747_1_837 (ec96553_3747_1_2660 g T a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec96553_3747_1_997 g T a)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_3747_1_837 ec96553_3747_1_616) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2668 g T a ec96553_3747_1_616 (ec96553_3747_1_997 g T a) (ec96553_3747_1_2451 g T a) (ec96553_3747_1_3269 g T a)

theorem ec96553_3747_1_3347 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18782552352) ec96553_3747_1_837 (ec96553_3747_1_2660 g T a)) (ec96553_3747_1_997 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_3747_1_837 ec96553_3747_1_616) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2676 g T a ec96553_3747_1_616 (ec96553_3747_1_997 g T a) (ec96553_3747_1_2451 g T a) (ec96553_3747_1_3269 g T a)

theorem ec96553_3747_1_3348 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18782552352) ec96553_3747_1_837 (ec96553_3747_1_2660 g T a) ec96553_3747_1_616 (ec96553_3747_1_2451 g T a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2678 g T a ec96553_3747_1_616 (ec96553_3747_1_997 g T a) (ec96553_3747_1_2451 g T a) (ec96553_3747_1_3269 g T a)

theorem ec96553_3747_1_3350 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @Eq.{1} Real (ec96553_3747_1_800 g T a) (ec96553_3747_1_557 g T a) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2536 g T a) (Nat.add ec96553_3747_1_1302 ec96553_3747_1_877) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2548 g T a (ec96553_3747_1_557 g T a) (ec96553_3747_1_800 g T a) ec96553_3747_1_1302 ec96553_3747_1_877 (ec96553_3747_1_2545 g T a (ec96553_3747_1_541 g T a) ec96553_3747_1_1288 (nat_lit 2) (ec96553_3747_1_2534 g T a ec96553_3747_1_666 (ec96553_3747_1_541 g T a) (ec96553_3747_1_2482 g T a) (ec96553_3747_1_2803 g T a))) (ec96553_3747_1_3186 g T a)

theorem ec96553_3747_1_3351 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2536 g T a) (Nat.mul (Nat.succ (nat_lit 131071)) ec96553_3747_1_1711) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2543 g T a ec96553_3747_1_1711 Bool.false (nat_lit 131071) (ec96553_3747_1_3325 g T a)

theorem ec96553_3747_1_3354 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec96553_3747_1_164 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2536 g T a) (Nat.add (nat_lit 0) ec96553_3747_1_749) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2544 g T a OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec96553_3747_1_164 (nat_lit 0) ec96553_3747_1_749 (ec96553_3747_1_2540 g T a) (ec96553_3747_1_3301 g T a)

theorem ec96553_3747_1_3355 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2536 g T a) (Nat.add (nat_lit 0) ec96553_3747_1_749) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_3354 g T a OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule

theorem ec96553_3747_1_3356 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2536 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec96553_3747_1_713 g)) ec96553_3747_1_949 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2536 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec96553_3747_1_395 g T) (ec96553_3747_1_713 g))) (Nat.add ec96553_3747_1_723 ec96553_3747_1_949) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2547 g T a (ec96553_3747_1_395 g T) (ec96553_3747_1_713 g) ec96553_3747_1_723 ec96553_3747_1_949 (ec96553_3747_1_3327 g T a)

theorem ec96553_3747_1_3373 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2669 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec96553_3747_1_93) ec96553_3747_1_1150 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2669 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec96553_3747_1_162 ec96553_3747_1_93)) (Nat.add ec96553_3747_1_1408 ec96553_3747_1_1150) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2689 g T a ec96553_3747_1_162 ec96553_3747_1_93 ec96553_3747_1_1408 ec96553_3747_1_1150 (ec96553_3747_1_3314 g T a)

theorem ec96553_3747_1_3380 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2536 g T a) (Nat.mul (Nat.succ (nat_lit 428095487)) ec96553_3747_1_772) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2543 g T a ec96553_3747_1_772 Bool.true (nat_lit 428095487) (ec96553_3747_1_3355 g T a)

theorem ec96553_3747_1_3383 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2669 g T a) (ec96553_3747_1_159 g T) ec96553_3747_1_1031 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2669 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec96553_3747_1_997 g T a) (ec96553_3747_1_159 g T)) (Nat.add ec96553_3747_1_1364 ec96553_3747_1_1031) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2697 g T a (ec96553_3747_1_997 g T a) (ec96553_3747_1_159 g T) ec96553_3747_1_1364 ec96553_3747_1_1031 (ec96553_3747_1_3347 g T a)

theorem ec96553_3747_1_3386 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2536 g T a) ec96553_3747_1_1648 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2536 g T a) (Nat.add ec96553_3747_1_1736 ec96553_3747_1_1648) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2546 g T a ec96553_3747_1_1736 ec96553_3747_1_1648 Bool.false Bool.false (ec96553_3747_1_3351 g T a)

theorem ec96553_3747_1_3388 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2669 g T a) (ec96553_3747_1_907 g T a) ec96553_3747_1_1767 → @Eq.{1} Real (ec96553_3747_1_997 g T a) (ec96553_3747_1_907 g T a) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2669 g T a) (Nat.add ec96553_3747_1_1354 ec96553_3747_1_1767) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2699 g T a (ec96553_3747_1_997 g T a) (ec96553_3747_1_907 g T a) ec96553_3747_1_1354 ec96553_3747_1_1767 (ec96553_3747_1_3345 g T a)

theorem ec96553_3747_1_3389 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @LE.le.{0} Real Real.instLE ec96553_3747_1_638 (ec96553_3747_1_83 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2536 g T a) (Nat.add ec96553_3747_1_940 ec96553_3747_1_1206) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_3151 g T a (ec96553_3747_1_2854 g T a)

theorem ec96553_3747_1_3394 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18782552352) ec96553_3747_1_837 (ec96553_3747_1_2660 g T a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec96553_3747_1_462 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_3747_1_837 ec96553_3747_1_592) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2668 g T a ec96553_3747_1_592 (ec96553_3747_1_462 g) (ec96553_3747_1_2439 g T a) (ec96553_3747_1_3348 g T a)

theorem ec96553_3747_1_3399 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18782552352) ec96553_3747_1_837 (ec96553_3747_1_2660 g T a)) (ec96553_3747_1_462 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_3747_1_837 ec96553_3747_1_592) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2676 g T a ec96553_3747_1_592 (ec96553_3747_1_462 g) (ec96553_3747_1_2439 g T a) (ec96553_3747_1_3348 g T a)

theorem ec96553_3747_1_3401 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18782552352) ec96553_3747_1_837 (ec96553_3747_1_2660 g T a) ec96553_3747_1_592 (ec96553_3747_1_2439 g T a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2678 g T a ec96553_3747_1_592 (ec96553_3747_1_462 g) (ec96553_3747_1_2439 g T a) (ec96553_3747_1_3348 g T a)

theorem ec96553_3747_1_3415 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2536 g T a) ec96553_3747_1_851 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2536 g T a) (Nat.add ec96553_3747_1_801 ec96553_3747_1_851) (Bool.or Bool.true Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2546 g T a ec96553_3747_1_801 ec96553_3747_1_851 Bool.true Bool.false (ec96553_3747_1_3380 g T a)

theorem ec96553_3747_1_3435 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2669 g T a) (ec96553_3747_1_91 g) ec96553_3747_1_1308 → @LE.le.{0} Real Real.instLE (ec96553_3747_1_462 g) (ec96553_3747_1_91 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2669 g T a) (Nat.add ec96553_3747_1_1338 ec96553_3747_1_1308) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2701 g T a (ec96553_3747_1_462 g) (ec96553_3747_1_91 g) ec96553_3747_1_1338 ec96553_3747_1_1308 (ec96553_3747_1_3394 g T a)

theorem ec96553_3747_1_3450 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18782552352) ec96553_3747_1_837 (ec96553_3747_1_2660 g T a) ec96553_3747_1_582 (ec96553_3747_1_2426 g T a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2678 g T a ec96553_3747_1_582 (ec96553_3747_1_91 g) (ec96553_3747_1_2426 g T a) (ec96553_3747_1_3401 g T a)

theorem ec96553_3747_1_3452 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18782552352) ec96553_3747_1_837 (ec96553_3747_1_2660 g T a)) (ec96553_3747_1_91 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_3747_1_837 ec96553_3747_1_582) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2676 g T a ec96553_3747_1_582 (ec96553_3747_1_91 g) (ec96553_3747_1_2426 g T a) (ec96553_3747_1_3401 g T a)

theorem ec96553_3747_1_3455 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18782552352) ec96553_3747_1_837 (ec96553_3747_1_2660 g T a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec96553_3747_1_91 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_3747_1_837 ec96553_3747_1_582) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2668 g T a ec96553_3747_1_582 (ec96553_3747_1_91 g) (ec96553_3747_1_2426 g T a) (ec96553_3747_1_3401 g T a)

theorem ec96553_3747_1_3460 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @Eq.{1} Real (ec96553_3747_1_559 g) (ec96553_3747_1_246 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2536 g T a) (Nat.add ec96553_3747_1_1148 ec96553_3747_1_1779) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2950 g T a (ec96553_3747_1_3112 g T a)

theorem ec96553_3747_1_3472 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2536 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec96553_3747_1_541 g T a) ec96553_3747_1_217) (Nat.add ec96553_3747_1_1294 ec96553_3747_1_760) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2542 g T a (ec96553_3747_1_541 g T a) ec96553_3747_1_217 ec96553_3747_1_1294 ec96553_3747_1_760 (ec96553_3747_1_2537 g T a ec96553_3747_1_666 (ec96553_3747_1_541 g T a) (ec96553_3747_1_2482 g T a) (ec96553_3747_1_2803 g T a)) (ec96553_3747_1_3330 g T a)

theorem ec96553_3747_1_3486 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2669 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec96553_3747_1_154 T)) ec96553_3747_1_1260 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2669 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec96553_3747_1_91 g) (ec96553_3747_1_154 T))) (Nat.add ec96553_3747_1_1323 ec96553_3747_1_1260) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2689 g T a (ec96553_3747_1_91 g) (ec96553_3747_1_154 T) ec96553_3747_1_1323 ec96553_3747_1_1260 (ec96553_3747_1_3455 g T a)

theorem ec96553_3747_1_3493 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18782552352) ec96553_3747_1_837 (ec96553_3747_1_2660 g T a) ec96553_3747_1_546 (ec96553_3747_1_2410 g T a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2678 g T a ec96553_3747_1_546 (ec96553_3747_1_83 g) (ec96553_3747_1_2410 g T a) (ec96553_3747_1_3450 g T a)

theorem ec96553_3747_1_3497 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18782552352) ec96553_3747_1_837 (ec96553_3747_1_2660 g T a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec96553_3747_1_83 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_3747_1_837 ec96553_3747_1_546) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2668 g T a ec96553_3747_1_546 (ec96553_3747_1_83 g) (ec96553_3747_1_2410 g T a) (ec96553_3747_1_3450 g T a)

theorem ec96553_3747_1_3498 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18782552352) ec96553_3747_1_837 (ec96553_3747_1_2660 g T a)) (ec96553_3747_1_83 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_3747_1_837 ec96553_3747_1_546) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2676 g T a ec96553_3747_1_546 (ec96553_3747_1_83 g) (ec96553_3747_1_2410 g T a) (ec96553_3747_1_3450 g T a)

theorem ec96553_3747_1_3500 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @Eq.{1} Real ec96553_3747_1_93 ec96553_3747_1_142 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2536 g T a) (Nat.add ec96553_3747_1_1110 ec96553_3747_1_1046) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_3054 g T a (ec96553_3747_1_3035 g T a)

theorem ec96553_3747_1_3501 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2536 g T a) (Nat.add ec96553_3747_1_1110 ec96553_3747_1_1046) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_3500 g T a ec96553_3747_1_221

theorem ec96553_3747_1_3502 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @Eq.{1} Real (ec96553_3747_1_713 g) (ec96553_3747_1_593 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2536 g T a) (Nat.add ec96553_3747_1_1100 ec96553_3747_1_969) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_3002 g T a (ec96553_3747_1_3089 g T a)

theorem ec96553_3747_1_3518 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2536 g T a) (Nat.mul (Nat.succ (nat_lit 12976127)) ec96553_3747_1_1674) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2543 g T a ec96553_3747_1_1674 Bool.false (nat_lit 12976127) (ec96553_3747_1_3501 g T a)

theorem ec96553_3747_1_3528 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2669 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) (ec96553_3747_1_83 g))) (Nat.mul (nat_lit 100) ec96553_3747_1_1293) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2712 g T a (ec96553_3747_1_83 g) ec96553_3747_1_1293 (nat_lit 100) (ec96553_3747_1_3497 g T a)

theorem ec96553_3747_1_3531 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2669 g T a) ec96553_3747_1_85 ec96553_3747_1_1477 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2669 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec96553_3747_1_83 g) ec96553_3747_1_85) (Nat.add ec96553_3747_1_1287 ec96553_3747_1_1477) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2697 g T a (ec96553_3747_1_83 g) ec96553_3747_1_85 ec96553_3747_1_1287 ec96553_3747_1_1477 (ec96553_3747_1_3498 g T a)

theorem ec96553_3747_1_3544 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18782552352) ec96553_3747_1_837 (ec96553_3747_1_2660 g T a)) (ec96553_3747_1_154 T) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_3747_1_837 ec96553_3747_1_537) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2676 g T a ec96553_3747_1_537 (ec96553_3747_1_154 T) (ec96553_3747_1_2390 g T a) (ec96553_3747_1_3493 g T a)

theorem ec96553_3747_1_3546 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18782552352) ec96553_3747_1_837 (ec96553_3747_1_2660 g T a) ec96553_3747_1_537 (ec96553_3747_1_2390 g T a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2678 g T a ec96553_3747_1_537 (ec96553_3747_1_154 T) (ec96553_3747_1_2390 g T a) (ec96553_3747_1_3493 g T a)

theorem ec96553_3747_1_3548 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18782552352) ec96553_3747_1_837 (ec96553_3747_1_2660 g T a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec96553_3747_1_154 T)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_3747_1_837 ec96553_3747_1_537) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2668 g T a ec96553_3747_1_537 (ec96553_3747_1_154 T) (ec96553_3747_1_2390 g T a) (ec96553_3747_1_3493 g T a)

theorem ec96553_3747_1_3565 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @Eq.{1} Real (ec96553_3747_1_800 g T a) (ec96553_3747_1_557 g T a) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2669 g T a) (Nat.add ec96553_3747_1_1407 ec96553_3747_1_1517) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_3258 g T a (ec96553_3747_1_2905 g T a)

theorem ec96553_3747_1_3577 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2669 g T a) (ec96553_3747_1_462 g) ec96553_3747_1_1337 → @Eq.{1} Real (ec96553_3747_1_462 g) (ec96553_3747_1_163 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2669 g T a) (Nat.add ec96553_3747_1_1325 ec96553_3747_1_1337) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2690 g T a (ec96553_3747_1_163 g) (ec96553_3747_1_462 g) ec96553_3747_1_1325 ec96553_3747_1_1337 (ec96553_3747_1_3528 g T a)

theorem ec96553_3747_1_3595 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18782552352) ec96553_3747_1_837 (ec96553_3747_1_2660 g T a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec96553_3747_1_1191 g T a)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_3747_1_837 ec96553_3747_1_513) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2668 g T a ec96553_3747_1_513 (ec96553_3747_1_1191 g T a) (ec96553_3747_1_2338 g T a) (ec96553_3747_1_3546 g T a)

theorem ec96553_3747_1_3599 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18782552352) ec96553_3747_1_837 (ec96553_3747_1_2660 g T a) ec96553_3747_1_513 (ec96553_3747_1_2338 g T a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2678 g T a ec96553_3747_1_513 (ec96553_3747_1_1191 g T a) (ec96553_3747_1_2338 g T a) (ec96553_3747_1_3546 g T a)

theorem ec96553_3747_1_3600 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18782552352) ec96553_3747_1_837 (ec96553_3747_1_2660 g T a)) (ec96553_3747_1_1191 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_3747_1_837 ec96553_3747_1_513) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2676 g T a ec96553_3747_1_513 (ec96553_3747_1_1191 g T a) (ec96553_3747_1_2338 g T a) (ec96553_3747_1_3546 g T a)

theorem ec96553_3747_1_3603 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @Eq.{1} Real ec96553_3747_1_85 ec96553_3747_1_160 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2536 g T a) (Nat.add ec96553_3747_1_1186 ec96553_3747_1_786) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2901 g T a (ec96553_3747_1_3305 g T a)

theorem ec96553_3747_1_3604 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2536 g T a) (Nat.add ec96553_3747_1_1186 ec96553_3747_1_786) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_3603 g T a ec96553_3747_1_210

theorem ec96553_3747_1_3614 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @LE.le.{0} Real Real.instLE ec96553_3747_1_226 (ec96553_3747_1_154 T) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2536 g T a) (Nat.add ec96553_3747_1_791 ec96553_3747_1_1140) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_3280 g T a (ec96553_3747_1_2959 g T a)

theorem ec96553_3747_1_3615 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2536 g T a) (Nat.mul (Nat.succ (nat_lit 131071)) ec96553_3747_1_1629) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2543 g T a ec96553_3747_1_1629 Bool.false (nat_lit 131071) (ec96553_3747_1_3604 g T a)

theorem ec96553_3747_1_3619 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @Eq.{1} Real ec96553_3747_1_638 ec96553_3747_1_98 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2536 g T a) (Nat.add ec96553_3747_1_998 ec96553_3747_1_923) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_3086 g T a (ec96553_3747_1_3119 g T a)

theorem ec96553_3747_1_3621 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2536 g T a) (Nat.add ec96553_3747_1_998 ec96553_3747_1_923) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_3619 g T a ec96553_3747_1_1050

theorem ec96553_3747_1_3622 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → ∀ (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2536 g T a) (Nat.add ec96553_3747_1_791 ec96553_3747_1_1140) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) (a : Bool) ↦ ec96553_3747_1_3614 g T a (ec96553_3747_1_2139 T hT)

theorem ec96553_3747_1_3634 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @Eq.{1} Real (ec96553_3747_1_593 g) (ec96553_3747_1_576 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2669 g T a) (Nat.add ec96553_3747_1_1462 ec96553_3747_1_1434) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_3117 g T a (ec96553_3747_1_3099 g T a)

theorem ec96553_3747_1_3636 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2669 g T a) (Nat.add ec96553_3747_1_1462 ec96553_3747_1_1434) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_3634 g T a (ec96553_3747_1_563 g)

theorem ec96553_3747_1_3641 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2669 g T a) (ec96553_3747_1_1118 g T a) ec96553_3747_1_1792 → @Eq.{1} Real (ec96553_3747_1_1191 g T a) (ec96553_3747_1_1118 g T a) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2669 g T a) (Nat.add ec96553_3747_1_1248 ec96553_3747_1_1792) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2699 g T a (ec96553_3747_1_1191 g T a) (ec96553_3747_1_1118 g T a) ec96553_3747_1_1248 ec96553_3747_1_1792 (ec96553_3747_1_3595 g T a)

theorem ec96553_3747_1_3645 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18782552352) ec96553_3747_1_837 (ec96553_3747_1_2660 g T a) ec96553_3747_1_495 (ec96553_3747_1_2257 g T a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2678 g T a ec96553_3747_1_495 (ec96553_3747_1_1331 g T) (ec96553_3747_1_2257 g T a) (ec96553_3747_1_3599 g T a)

theorem ec96553_3747_1_3649 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18782552352) ec96553_3747_1_837 (ec96553_3747_1_2660 g T a)) (ec96553_3747_1_1331 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_3747_1_837 ec96553_3747_1_495) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2676 g T a ec96553_3747_1_495 (ec96553_3747_1_1331 g T) (ec96553_3747_1_2257 g T a) (ec96553_3747_1_3599 g T a)

theorem ec96553_3747_1_3650 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18782552352) ec96553_3747_1_837 (ec96553_3747_1_2660 g T a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec96553_3747_1_1331 g T)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_3747_1_837 ec96553_3747_1_495) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2668 g T a ec96553_3747_1_495 (ec96553_3747_1_1331 g T) (ec96553_3747_1_2257 g T a) (ec96553_3747_1_3599 g T a)

theorem ec96553_3747_1_3660 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2536 g T a) (Nat.mul (Nat.succ (nat_lit 12976127)) ec96553_3747_1_1617) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2543 g T a ec96553_3747_1_1617 Bool.false (nat_lit 12976127) (ec96553_3747_1_3621 g T a)

theorem ec96553_3747_1_3664 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → ∀ (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2536 g T a) (Nat.mul (Nat.succ (nat_lit 131071)) ec96553_3747_1_1612) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) (a : Bool) ↦ ec96553_3747_1_2543 g T a ec96553_3747_1_1612 Bool.false (nat_lit 131071) (ec96553_3747_1_3622 g T hT a)

theorem ec96553_3747_1_3678 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2669 g T a) (Nat.mul (Nat.succ (nat_lit 524287)) ec96553_3747_1_1984) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2715 g T a ec96553_3747_1_1984 Bool.false (nat_lit 524287) (ec96553_3747_1_3636 g T a)

theorem ec96553_3747_1_3681 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2669 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec96553_3747_1_1331 g T)) (Nat.mul (nat_lit 2) ec96553_3747_1_1209) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2695 g T a (ec96553_3747_1_1331 g T) ec96553_3747_1_1209 (nat_lit 2) (ec96553_3747_1_3649 g T a)

theorem ec96553_3747_1_3689 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18782552352) ec96553_3747_1_837 (ec96553_3747_1_2660 g T a) ec96553_3747_1_466 (ec96553_3747_1_2219 g T a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2678 g T a ec96553_3747_1_466 ec96553_3747_1_84 (ec96553_3747_1_2219 g T a) (ec96553_3747_1_3645 g T a)

theorem ec96553_3747_1_3693 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18782552352) ec96553_3747_1_837 (ec96553_3747_1_2660 g T a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec96553_3747_1_84) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_3747_1_837 ec96553_3747_1_466) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2668 g T a ec96553_3747_1_466 ec96553_3747_1_84 (ec96553_3747_1_2219 g T a) (ec96553_3747_1_3645 g T a)

theorem ec96553_3747_1_3695 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2669 g T a) (ec96553_3747_1_1191 g T a) ec96553_3747_1_1233 → @LT.lt.{0} Real Real.instLT (ec96553_3747_1_1331 g T) (ec96553_3747_1_1191 g T a) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2669 g T a) (Nat.add ec96553_3747_1_1210 ec96553_3747_1_1233) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2686 g T a (ec96553_3747_1_1331 g T) (ec96553_3747_1_1191 g T a) ec96553_3747_1_1210 ec96553_3747_1_1233 (ec96553_3747_1_3650 g T a)

theorem ec96553_3747_1_3698 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @LE.le.{0} Real Real.instLE ec96553_3747_1_485 ec96553_3747_1_148 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2536 g T a) (Nat.add ec96553_3747_1_865 ec96553_3747_1_1090) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_3250 g T a (ec96553_3747_1_3030 g T a)

theorem ec96553_3747_1_3699 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2536 g T a) (Nat.add ec96553_3747_1_865 ec96553_3747_1_1090) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_3698 g T a ec96553_3747_1_344

theorem ec96553_3747_1_3722 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2536 g T a) (Nat.mul (Nat.succ (nat_lit 506879)) ec96553_3747_1_1624) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2543 g T a ec96553_3747_1_1624 Bool.false (nat_lit 506879) (ec96553_3747_1_3699 g T a)

theorem ec96553_3747_1_3723 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @Eq.{1} Real (ec96553_3747_1_713 g) (ec96553_3747_1_593 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2669 g T a) (Nat.add ec96553_3747_1_1441 ec96553_3747_1_1419) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_3138 g T a (ec96553_3747_1_3163 g T a)

theorem ec96553_3747_1_3729 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2669 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec96553_3747_1_84)) (Nat.mul (nat_lit 10) ec96553_3747_1_1175) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2712 g T a ec96553_3747_1_84 ec96553_3747_1_1175 (nat_lit 10) (ec96553_3747_1_3693 g T a)

theorem ec96553_3747_1_3737 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18782552352) ec96553_3747_1_837 (ec96553_3747_1_2660 g T a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec96553_3747_1_93) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_3747_1_837 ec96553_3747_1_439) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2668 g T a ec96553_3747_1_439 ec96553_3747_1_93 (ec96553_3747_1_2183 g T a) (ec96553_3747_1_3689 g T a)

theorem ec96553_3747_1_3739 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18782552352) ec96553_3747_1_837 (ec96553_3747_1_2660 g T a)) ec96553_3747_1_93 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_3747_1_837 ec96553_3747_1_439) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2676 g T a ec96553_3747_1_439 ec96553_3747_1_93 (ec96553_3747_1_2183 g T a) (ec96553_3747_1_3689 g T a)

theorem ec96553_3747_1_3741 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18782552352) ec96553_3747_1_837 (ec96553_3747_1_2660 g T a) ec96553_3747_1_439 (ec96553_3747_1_2183 g T a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2678 g T a ec96553_3747_1_439 ec96553_3747_1_93 (ec96553_3747_1_2183 g T a) (ec96553_3747_1_3689 g T a)

theorem ec96553_3747_1_3756 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @Eq.{1} Real ec96553_3747_1_85 ec96553_3747_1_160 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2669 g T a) (Nat.add ec96553_3747_1_1468 ec96553_3747_1_1392) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_3024 g T a (ec96553_3747_1_3316 g T a)

theorem ec96553_3747_1_3758 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2669 g T a) (Nat.add ec96553_3747_1_1468 ec96553_3747_1_1392) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_3756 g T a ec96553_3747_1_210

theorem ec96553_3747_1_3763 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2536 g T a) ec96553_3747_1_2179 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2536 g T a) (Nat.add ec96553_3747_1_1649 ec96553_3747_1_2179) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2546 g T a ec96553_3747_1_1649 ec96553_3747_1_2179 Bool.false Bool.false (ec96553_3747_1_3722 g T a)

theorem ec96553_3747_1_3786 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2536 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec96553_3747_1_162 ec96553_3747_1_93)) (Nat.add ec96553_3747_1_797 ec96553_3747_1_1039) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_3338 g T a (ec96553_3747_1_3034 g T a)

theorem ec96553_3747_1_3787 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18782552352) ec96553_3747_1_837 (ec96553_3747_1_2660 g T a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec96553_3747_1_98) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_3747_1_837 ec96553_3747_1_409) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2668 g T a ec96553_3747_1_409 ec96553_3747_1_98 (ec96553_3747_1_2148 g T a) (ec96553_3747_1_3741 g T a)

theorem ec96553_3747_1_3791 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18782552352) ec96553_3747_1_837 (ec96553_3747_1_2660 g T a)) ec96553_3747_1_98 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_3747_1_837 ec96553_3747_1_409) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2676 g T a ec96553_3747_1_409 ec96553_3747_1_98 (ec96553_3747_1_2148 g T a) (ec96553_3747_1_3741 g T a)

theorem ec96553_3747_1_3795 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18782552352) ec96553_3747_1_837 (ec96553_3747_1_2660 g T a) ec96553_3747_1_409 (ec96553_3747_1_2148 g T a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2678 g T a ec96553_3747_1_409 ec96553_3747_1_98 (ec96553_3747_1_2148 g T a) (ec96553_3747_1_3741 g T a)

theorem ec96553_3747_1_3803 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2669 g T a) (Nat.mul (Nat.succ (nat_lit 524287)) ec96553_3747_1_1968) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2715 g T a ec96553_3747_1_1968 Bool.false (nat_lit 524287) (ec96553_3747_1_3758 g T a)

theorem ec96553_3747_1_3806 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2536 g T a) ec96553_3747_1_98 ec96553_3747_1_1001 → @Eq.{1} Real ec96553_3747_1_98 ec96553_3747_1_299 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2536 g T a) (Nat.add ec96553_3747_1_1594 ec96553_3747_1_1001) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2548 g T a ec96553_3747_1_299 ec96553_3747_1_98 ec96553_3747_1_1594 ec96553_3747_1_1001 (ec96553_3747_1_3786 g T a)

theorem ec96553_3747_1_3825 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2669 g T a) ec96553_3747_1_638 ec96553_3747_1_1099 → @Eq.{1} Real ec96553_3747_1_638 ec96553_3747_1_98 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2669 g T a) (Nat.add ec96553_3747_1_1141 ec96553_3747_1_1099) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2690 g T a ec96553_3747_1_98 ec96553_3747_1_638 ec96553_3747_1_1141 ec96553_3747_1_1099 (ec96553_3747_1_3787 g T a)

theorem ec96553_3747_1_3830 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18782552352) ec96553_3747_1_837 (ec96553_3747_1_2660 g T a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec96553_3747_1_638) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_3747_1_837 ec96553_3747_1_390) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2668 g T a ec96553_3747_1_390 ec96553_3747_1_638 (ec96553_3747_1_1976 g T a) (ec96553_3747_1_3795 g T a)

theorem ec96553_3747_1_3832 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18782552352) ec96553_3747_1_837 (ec96553_3747_1_2660 g T a) ec96553_3747_1_390 (ec96553_3747_1_1976 g T a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2678 g T a ec96553_3747_1_390 ec96553_3747_1_638 (ec96553_3747_1_1976 g T a) (ec96553_3747_1_3795 g T a)

theorem ec96553_3747_1_3835 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18782552352) ec96553_3747_1_837 (ec96553_3747_1_2660 g T a)) ec96553_3747_1_638 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_3747_1_837 ec96553_3747_1_390) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2676 g T a ec96553_3747_1_390 ec96553_3747_1_638 (ec96553_3747_1_1976 g T a) (ec96553_3747_1_3795 g T a)

theorem ec96553_3747_1_3852 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2669 g T a) ec96553_3747_1_1946 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2669 g T a) (Nat.add ec96553_3747_1_1991 ec96553_3747_1_1946) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2693 g T a ec96553_3747_1_1991 ec96553_3747_1_1946 Bool.false Bool.false (ec96553_3747_1_3803 g T a)

theorem ec96553_3747_1_3859 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18782552352) ec96553_3747_1_837 (ec96553_3747_1_2660 g T a)) (ec96553_3747_1_781 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_3747_1_837 ec96553_3747_1_354) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2676 g T a ec96553_3747_1_354 (ec96553_3747_1_781 g T) (ec96553_3747_1_1651 g T a) (ec96553_3747_1_3832 g T a)

theorem ec96553_3747_1_3860 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18782552352) ec96553_3747_1_837 (ec96553_3747_1_2660 g T a) ec96553_3747_1_354 (ec96553_3747_1_1651 g T a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2678 g T a ec96553_3747_1_354 (ec96553_3747_1_781 g T) (ec96553_3747_1_1651 g T a) (ec96553_3747_1_3832 g T a)

theorem ec96553_3747_1_3862 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18782552352) ec96553_3747_1_837 (ec96553_3747_1_2660 g T a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec96553_3747_1_781 g T)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_3747_1_837 ec96553_3747_1_354) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2668 g T a ec96553_3747_1_354 (ec96553_3747_1_781 g T) (ec96553_3747_1_1651 g T a) (ec96553_3747_1_3832 g T a)

theorem ec96553_3747_1_3867 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2669 g T a) (ec96553_3747_1_83 g) ec96553_3747_1_1287 → @LE.le.{0} Real Real.instLE ec96553_3747_1_638 (ec96553_3747_1_83 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2669 g T a) (Nat.add ec96553_3747_1_1107 ec96553_3747_1_1287) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2701 g T a ec96553_3747_1_638 (ec96553_3747_1_83 g) ec96553_3747_1_1107 ec96553_3747_1_1287 (ec96553_3747_1_3830 g T a)

theorem ec96553_3747_1_3869 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2536 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec96553_3747_1_395 g T) (ec96553_3747_1_713 g))) (Nat.add ec96553_3747_1_723 ec96553_3747_1_949) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_3356 g T a (ec96553_3747_1_3087 g T a)

theorem ec96553_3747_1_3888 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2536 g T a) (ec96553_3747_1_979 g T) ec96553_3747_1_1312 → @Eq.{1} Real (ec96553_3747_1_979 g T) (ec96553_3747_1_916 g T) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2536 g T a) (Nat.add ec96553_3747_1_1538 ec96553_3747_1_1312) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2548 g T a (ec96553_3747_1_916 g T) (ec96553_3747_1_979 g T) ec96553_3747_1_1538 ec96553_3747_1_1312 (ec96553_3747_1_3869 g T a)

theorem ec96553_3747_1_3891 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18782552352) ec96553_3747_1_837 (ec96553_3747_1_2660 g T a) ec96553_3747_1_306 (ec96553_3747_1_1565 g T a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2678 g T a ec96553_3747_1_306 (ec96553_3747_1_159 g T) (ec96553_3747_1_1565 g T a) (ec96553_3747_1_3860 g T a)

theorem ec96553_3747_1_3893 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18782552352) ec96553_3747_1_837 (ec96553_3747_1_2660 g T a)) (ec96553_3747_1_159 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_3747_1_837 ec96553_3747_1_306) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2676 g T a ec96553_3747_1_306 (ec96553_3747_1_159 g T) (ec96553_3747_1_1565 g T a) (ec96553_3747_1_3860 g T a)

theorem ec96553_3747_1_3894 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18782552352) ec96553_3747_1_837 (ec96553_3747_1_2660 g T a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec96553_3747_1_159 g T)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_3747_1_837 ec96553_3747_1_306) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2668 g T a ec96553_3747_1_306 (ec96553_3747_1_159 g T) (ec96553_3747_1_1565 g T a) (ec96553_3747_1_3860 g T a)

theorem ec96553_3747_1_3903 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2536 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec96553_3747_1_558 g T a) ec96553_3747_1_489) (Nat.add ec96553_3747_1_805 ec96553_3747_1_880) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_3251 g T a (ec96553_3747_1_3225 g T a)

theorem ec96553_3747_1_3907 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2669 g T a) (ec96553_3747_1_799 g T a) ec96553_3747_1_1636 → @LE.le.{0} Real Real.instLE (ec96553_3747_1_781 g T) (ec96553_3747_1_799 g T a) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2669 g T a) (Nat.add ec96553_3747_1_1075 ec96553_3747_1_1636) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2701 g T a (ec96553_3747_1_781 g T) (ec96553_3747_1_799 g T a) ec96553_3747_1_1075 ec96553_3747_1_1636 (ec96553_3747_1_3862 g T a)

theorem ec96553_3747_1_3909 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @Eq.{1} Real (ec96553_3747_1_395 g T) (ec96553_3747_1_294 g T) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2536 g T a) (Nat.add ec96553_3747_1_1764 ec96553_3747_1_735) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_3173 g T a (ec96553_3747_1_3326 g T a)

theorem ec96553_3747_1_3916 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2669 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec96553_3747_1_83 g) ec96553_3747_1_85) (Nat.add ec96553_3747_1_1287 ec96553_3747_1_1477) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_3531 g T a (ec96553_3747_1_2997 g T a)

theorem ec96553_3747_1_3921 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @Eq.{1} Real ec96553_3747_1_89 ec96553_3747_1_468 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2536 g T a) (Nat.add ec96553_3747_1_841 ec96553_3747_1_761) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_3233 g T a (ec96553_3747_1_3278 g T a)

theorem ec96553_3747_1_3922 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2536 g T a) (Nat.add ec96553_3747_1_841 ec96553_3747_1_761) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_3921 g T a (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.true)

theorem ec96553_3747_1_3930 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2669 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 8) (ec96553_3747_1_159 g T))) (Nat.mul (nat_lit 8) ec96553_3747_1_1041) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2712 g T a (ec96553_3747_1_159 g T) ec96553_3747_1_1041 (nat_lit 8) (ec96553_3747_1_3894 g T a)

theorem ec96553_3747_1_3932 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18782552352) ec96553_3747_1_837 (ec96553_3747_1_2660 g T a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec96553_3747_1_468) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_3747_1_837 ec96553_3747_1_248) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2668 g T a ec96553_3747_1_248 ec96553_3747_1_468 (ec96553_3747_1_1269 g T a) (ec96553_3747_1_3891 g T a)

theorem ec96553_3747_1_3933 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18782552352) ec96553_3747_1_837 (ec96553_3747_1_2660 g T a) ec96553_3747_1_248 (ec96553_3747_1_1269 g T a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2678 g T a ec96553_3747_1_248 ec96553_3747_1_468 (ec96553_3747_1_1269 g T a) (ec96553_3747_1_3891 g T a)

theorem ec96553_3747_1_3938 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18782552352) ec96553_3747_1_837 (ec96553_3747_1_2660 g T a)) ec96553_3747_1_468 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_3747_1_837 ec96553_3747_1_248) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2676 g T a ec96553_3747_1_248 ec96553_3747_1_468 (ec96553_3747_1_1269 g T a) (ec96553_3747_1_3891 g T a)

theorem ec96553_3747_1_3941 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @Eq.{1} Real ec96553_3747_1_468 ec96553_3747_1_164 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2536 g T a) (Nat.add ec96553_3747_1_747 ec96553_3747_1_845) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_3334 g T a (ec96553_3747_1_3198 g T a)

theorem ec96553_3747_1_3942 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2536 g T a) (Nat.add ec96553_3747_1_747 ec96553_3747_1_845) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_3941 g T a ec96553_3747_1_586

theorem ec96553_3747_1_3943 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2536 g T a) (Nat.mul (Nat.succ (nat_lit 129499135)) ec96553_3747_1_1502) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2543 g T a ec96553_3747_1_1502 Bool.false (nat_lit 129499135) (ec96553_3747_1_3922 g T a)

theorem ec96553_3747_1_3947 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @Eq.{1} Real (ec96553_3747_1_979 g T) (ec96553_3747_1_916 g T) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2536 g T a) (Nat.add ec96553_3747_1_1538 ec96553_3747_1_1312) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_3888 g T a (ec96553_3747_1_2537 g T a ec96553_3747_1_687 (ec96553_3747_1_979 g T) (ec96553_3747_1_2500 g T a) (ec96553_3747_1_2535 g T a))

theorem ec96553_3747_1_3959 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2536 g T a) (Nat.mul (Nat.succ (nat_lit 430192639)) ec96553_3747_1_1491) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2543 g T a ec96553_3747_1_1491 Bool.false (nat_lit 430192639) (ec96553_3747_1_3942 g T a)

theorem ec96553_3747_1_3960 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18782552352) ec96553_3747_1_837 (ec96553_3747_1_2660 g T a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec96553_3747_1_558 g T a)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_3747_1_837 ec96553_3747_1_194) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2668 g T a ec96553_3747_1_194 (ec96553_3747_1_558 g T a) (ec96553_3747_1_716 g T) (ec96553_3747_1_3933 g T a)

theorem ec96553_3747_1_3966 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18782552352) ec96553_3747_1_837 (ec96553_3747_1_2660 g T a) ec96553_3747_1_194 (ec96553_3747_1_716 g T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2678 g T a ec96553_3747_1_194 (ec96553_3747_1_558 g T a) (ec96553_3747_1_716 g T) (ec96553_3747_1_3933 g T a)

theorem ec96553_3747_1_3967 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18782552352) ec96553_3747_1_837 (ec96553_3747_1_2660 g T a)) (ec96553_3747_1_558 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_3747_1_837 ec96553_3747_1_194) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2676 g T a ec96553_3747_1_194 (ec96553_3747_1_558 g T a) (ec96553_3747_1_716 g T) (ec96553_3747_1_3933 g T a)

theorem ec96553_3747_1_3969 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2669 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) ec96553_3747_1_468) (Nat.mul (nat_lit 3) ec96553_3747_1_986) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2695 g T a ec96553_3747_1_468 ec96553_3747_1_986 (nat_lit 3) (ec96553_3747_1_3938 g T a)

theorem ec96553_3747_1_3979 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2669 g T a) ec96553_3747_1_89 ec96553_3747_1_1372 → @Eq.{1} Real ec96553_3747_1_89 ec96553_3747_1_468 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2669 g T a) (Nat.add ec96553_3747_1_992 ec96553_3747_1_1372) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2690 g T a ec96553_3747_1_468 ec96553_3747_1_89 ec96553_3747_1_992 ec96553_3747_1_1372 (ec96553_3747_1_3932 g T a)

theorem ec96553_3747_1_3980 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2669 g T a) (ec96553_3747_1_762 g T) ec96553_3747_1_1524 → @LT.lt.{0} Real Real.instLT (ec96553_3747_1_224 g T) (ec96553_3747_1_762 g T) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2669 g T a) (Nat.add ec96553_3747_1_1078 ec96553_3747_1_1524) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2686 g T a (ec96553_3747_1_224 g T) (ec96553_3747_1_762 g T) ec96553_3747_1_1078 ec96553_3747_1_1524 (ec96553_3747_1_3930 g T a)

theorem ec96553_3747_1_3991 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2536 g T a) ec96553_3747_1_2188 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2536 g T a) (Nat.add ec96553_3747_1_1510 ec96553_3747_1_2188) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2546 g T a ec96553_3747_1_1510 ec96553_3747_1_2188 Bool.false Bool.false (ec96553_3747_1_3959 g T a)

theorem ec96553_3747_1_3997 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @Eq.{1} Real (ec96553_3747_1_979 g T) (ec96553_3747_1_781 g T) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2669 g T a) (Nat.add ec96553_3747_1_1536 ec96553_3747_1_1080) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2699 g T a (ec96553_3747_1_979 g T) (ec96553_3747_1_781 g T) ec96553_3747_1_1536 ec96553_3747_1_1080 (ec96553_3747_1_2668 g T a ec96553_3747_1_809 (ec96553_3747_1_979 g T) (ec96553_3747_1_2646 g T a) (ec96553_3747_1_2681 g T a)) (ec96553_3747_1_3859 g T a)

theorem ec96553_3747_1_4003 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18782552352) ec96553_3747_1_837 (ec96553_3747_1_2660 g T a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec96553_3747_1_226) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_3747_1_837 ec96553_3747_1_104) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2668 g T a ec96553_3747_1_104 ec96553_3747_1_226 (ec96553_3747_1_567 g T) (ec96553_3747_1_3966 g T a)

theorem ec96553_3747_1_4008 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18782552352) ec96553_3747_1_837 (ec96553_3747_1_2660 g T a) ec96553_3747_1_104 (ec96553_3747_1_567 g T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2678 g T a ec96553_3747_1_104 ec96553_3747_1_226 (ec96553_3747_1_567 g T) (ec96553_3747_1_3966 g T a)

theorem ec96553_3747_1_4009 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18782552352) ec96553_3747_1_837 (ec96553_3747_1_2660 g T a)) ec96553_3747_1_226 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_3747_1_837 ec96553_3747_1_104) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2676 g T a ec96553_3747_1_104 ec96553_3747_1_226 (ec96553_3747_1_567 g T) (ec96553_3747_1_3966 g T a)

theorem ec96553_3747_1_4014 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2669 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec96553_3747_1_558 g T a))) (Nat.mul (nat_lit 65536) ec96553_3747_1_965) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2712 g T a (ec96553_3747_1_558 g T a) ec96553_3747_1_965 (nat_lit 65536) (ec96553_3747_1_3960 g T a)

theorem ec96553_3747_1_4019 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2669 g T a) ec96553_3747_1_489 ec96553_3747_1_1029 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2669 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec96553_3747_1_558 g T a) ec96553_3747_1_489) (Nat.add ec96553_3747_1_952 ec96553_3747_1_1029) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2697 g T a (ec96553_3747_1_558 g T a) ec96553_3747_1_489 ec96553_3747_1_952 ec96553_3747_1_1029 (ec96553_3747_1_3967 g T a)

theorem ec96553_3747_1_4035 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @Eq.{1} Real (ec96553_3747_1_1363 g T) (ec96553_3747_1_947 g T) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2669 g T a) (Nat.add ec96553_3747_1_1493 ec96553_3747_1_1222) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2974 g T a (ec96553_3747_1_3681 g T a)

theorem ec96553_3747_1_4043 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18782552352) ec96553_3747_1_837 (ec96553_3747_1_2660 g T a)) ec96553_3747_1_164 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_3747_1_837 ec96553_3747_1_47) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2676 g T a ec96553_3747_1_47 ec96553_3747_1_164 (ec96553_3747_1_452 g T) (ec96553_3747_1_4008 g T a)

theorem ec96553_3747_1_4045 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18782552352) ec96553_3747_1_837 (ec96553_3747_1_2660 g T a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec96553_3747_1_164) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_3747_1_837 ec96553_3747_1_47) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2668 g T a ec96553_3747_1_47 ec96553_3747_1_164 (ec96553_3747_1_452 g T) (ec96553_3747_1_4008 g T a)

theorem ec96553_3747_1_4050 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18782552352) ec96553_3747_1_837 (ec96553_3747_1_2660 g T a) ec96553_3747_1_47 (ec96553_3747_1_452 g T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2678 g T a ec96553_3747_1_47 ec96553_3747_1_164 (ec96553_3747_1_452 g T) (ec96553_3747_1_4008 g T a)

theorem ec96553_3747_1_4054 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2669 g T a) (ec96553_3747_1_154 T) ec96553_3747_1_1271 → @LE.le.{0} Real Real.instLE ec96553_3747_1_226 (ec96553_3747_1_154 T) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2669 g T a) (Nat.add ec96553_3747_1_943 ec96553_3747_1_1271) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2701 g T a ec96553_3747_1_226 (ec96553_3747_1_154 T) ec96553_3747_1_943 ec96553_3747_1_1271 (ec96553_3747_1_4003 g T a)

theorem ec96553_3747_1_4061 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2669 g T a) (ec96553_3747_1_629 g T a) ec96553_3747_1_1855 → @LT.lt.{0} Real Real.instLT (ec96553_3747_1_584 g T a) (ec96553_3747_1_629 g T a) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2669 g T a) (Nat.add ec96553_3747_1_991 ec96553_3747_1_1855) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2686 g T a (ec96553_3747_1_584 g T a) (ec96553_3747_1_629 g T a) ec96553_3747_1_991 ec96553_3747_1_1855 (ec96553_3747_1_4014 g T a)

theorem ec96553_3747_1_4084 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18782552352) ec96553_3747_1_837 (ec96553_3747_1_2660 g T a)) (ec96553_3747_1_395 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_3747_1_837 (nat_lit 1)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2676 g T a (nat_lit 1) (ec96553_3747_1_395 g T) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 18782552352)) (ec96553_3747_1_4050 g T a)

theorem ec96553_3747_1_4085 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18782552352) ec96553_3747_1_837 (ec96553_3747_1_2660 g T a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec96553_3747_1_395 g T)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_3747_1_837 (nat_lit 1)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2668 g T a (nat_lit 1) (ec96553_3747_1_395 g T) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 18782552352)) (ec96553_3747_1_4050 g T a)

theorem ec96553_3747_1_4091 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @Eq.{1} Real ec96553_3747_1_226 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2669 g T a) (Nat.add (nat_lit 0) ec96553_3747_1_920) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2690 g T a OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec96553_3747_1_226 (nat_lit 0) ec96553_3747_1_920 (ec96553_3747_1_2709 g T a) (ec96553_3747_1_4009 g T a)

theorem ec96553_3747_1_4093 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2669 g T a) (Nat.add (nat_lit 0) ec96553_3747_1_920) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_4091 g T a (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule Bool.true)

theorem ec96553_3747_1_4097 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2669 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec96553_3747_1_164) (Nat.mul (nat_lit 1048576) ec96553_3747_1_906) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2695 g T a ec96553_3747_1_164 ec96553_3747_1_906 (nat_lit 1048576) (ec96553_3747_1_4043 g T a)

theorem ec96553_3747_1_4100 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2669 g T a) ec96553_3747_1_468 ec96553_3747_1_986 → @Eq.{1} Real ec96553_3747_1_468 ec96553_3747_1_164 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2669 g T a) (Nat.add ec96553_3747_1_900 ec96553_3747_1_986) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2690 g T a ec96553_3747_1_164 ec96553_3747_1_468 ec96553_3747_1_900 ec96553_3747_1_986 (ec96553_3747_1_4045 g T a)

theorem ec96553_3747_1_4122 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec96553_3747_1_164 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2669 g T a) (Nat.add (nat_lit 0) ec96553_3747_1_906) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2686 g T a OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec96553_3747_1_164 (nat_lit 0) ec96553_3747_1_906 (ec96553_3747_1_2709 g T a) (ec96553_3747_1_4043 g T a)

theorem ec96553_3747_1_4126 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2669 g T a) (Nat.add (nat_lit 0) ec96553_3747_1_906) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_4122 g T a OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule

theorem ec96553_3747_1_4130 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2669 g T a) (Nat.mul (Nat.succ (nat_lit 524287)) ec96553_3747_1_954) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2715 g T a ec96553_3747_1_954 Bool.false (nat_lit 524287) (ec96553_3747_1_4093 g T a)

theorem ec96553_3747_1_4133 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2669 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec96553_3747_1_713 g)) ec96553_3747_1_1412 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2669 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec96553_3747_1_395 g T) (ec96553_3747_1_713 g))) (Nat.add ec96553_3747_1_885 ec96553_3747_1_1412) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2689 g T a (ec96553_3747_1_395 g T) (ec96553_3747_1_713 g) ec96553_3747_1_885 ec96553_3747_1_1412 (ec96553_3747_1_4085 g T a)

theorem ec96553_3747_1_4139 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2536 g T a) (Nat.add ec96553_3747_1_801 ec96553_3747_1_851) (Bool.or Bool.true Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_3415 g T a (ec96553_3747_1_3329 g T a)

theorem ec96553_3747_1_4156 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @LT.lt.{0} Real Real.instLT (ec96553_3747_1_584 g T a) (ec96553_3747_1_629 g T a) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2536 g T a) (Nat.add ec96553_3747_1_842 ec96553_3747_1_1661) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_3285 g T a (ec96553_3747_1_3472 g T a)

theorem ec96553_3747_1_4160 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2536 g T a) (Nat.add ec96553_3747_1_842 ec96553_3747_1_1661) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_4156 g T a (ec96553_3747_1_1121 g T a)

theorem ec96553_3747_1_4162 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @LT.lt.{0} Real Real.instLT (ec96553_3747_1_224 g T) (ec96553_3747_1_762 g T) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2669 g T a) (Nat.add ec96553_3747_1_1078 ec96553_3747_1_1524) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_3980 g T a (ec96553_3747_1_2832 g T a)

theorem ec96553_3747_1_4166 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2669 g T a) (Nat.mul (Nat.succ (nat_lit 1712381943)) ec96553_3747_1_931) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2715 g T a ec96553_3747_1_931 Bool.true (nat_lit 1712381943) (ec96553_3747_1_4126 g T a)

theorem ec96553_3747_1_4168 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2536 g T a) ec96553_3747_1_2286 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2536 g T a) (Nat.add ec96553_3747_1_1532 ec96553_3747_1_2286) (Bool.or Bool.true Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2546 g T a ec96553_3747_1_1532 ec96553_3747_1_2286 Bool.true Bool.false (ec96553_3747_1_4139 g T a)

theorem ec96553_3747_1_4174 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2536 g T a) (Nat.mul (Nat.succ (nat_lit 1)) ec96553_3747_1_1955) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2543 g T a ec96553_3747_1_1955 Bool.true (nat_lit 1) (ec96553_3747_1_4160 g T a)

theorem ec96553_3747_1_4194 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2669 g T a) ec96553_3747_1_1012 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2669 g T a) (Nat.add ec96553_3747_1_978 ec96553_3747_1_1012) (Bool.or Bool.true Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2693 g T a ec96553_3747_1_978 ec96553_3747_1_1012 Bool.true Bool.false (ec96553_3747_1_4166 g T a)

theorem ec96553_3747_1_4201 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2536 g T a) ec96553_3747_1_1845 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2536 g T a) (Nat.add ec96553_3747_1_1962 ec96553_3747_1_1845) (Bool.or Bool.true Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2546 g T a ec96553_3747_1_1962 ec96553_3747_1_1845 Bool.true Bool.false (ec96553_3747_1_4174 g T a)

theorem ec96553_3747_1_4230 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @Eq.{1} Real ec96553_3747_1_98 ec96553_3747_1_299 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2536 g T a) (Nat.add ec96553_3747_1_1594 ec96553_3747_1_1001) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_3806 g T a (ec96553_3747_1_3064 g T a)

theorem ec96553_3747_1_4231 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2536 g T a) (Nat.add ec96553_3747_1_1594 ec96553_3747_1_1001) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_4230 g T a ec96553_3747_1_338

theorem ec96553_3747_1_4235 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @LE.le.{0} Real Real.instLE (ec96553_3747_1_462 g) (ec96553_3747_1_91 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2669 g T a) (Nat.add ec96553_3747_1_1338 ec96553_3747_1_1308) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_3435 g T a (ec96553_3747_1_3452 g T a)

theorem ec96553_3747_1_4249 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2536 g T a) (Nat.mul (Nat.succ (nat_lit 12976127)) ec96553_3747_1_1938) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2543 g T a ec96553_3747_1_1938 Bool.false (nat_lit 12976127) (ec96553_3747_1_4231 g T a)

theorem ec96553_3747_1_4261 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2536 g T a) ec96553_3747_1_1686 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2536 g T a) (Nat.add ec96553_3747_1_1945 ec96553_3747_1_1686) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2546 g T a ec96553_3747_1_1945 ec96553_3747_1_1686 Bool.false Bool.false (ec96553_3747_1_4249 g T a)

theorem ec96553_3747_1_4287 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @Eq.{1} Real (ec96553_3747_1_462 g) (ec96553_3747_1_163 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2669 g T a) (Nat.add ec96553_3747_1_1325 ec96553_3747_1_1337) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_3577 g T a (ec96553_3747_1_3399 g T a)

theorem ec96553_3747_1_4291 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2669 g T a) (Nat.add ec96553_3747_1_1325 ec96553_3747_1_1337) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_4287 g T a (ec96553_3747_1_368 g)

theorem ec96553_3747_1_4307 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2669 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec96553_3747_1_541 g T a) ec96553_3747_1_217) (Nat.add ec96553_3747_1_1509 ec96553_3747_1_929) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2910 g T a (ec96553_3747_1_4097 g T a)

theorem ec96553_3747_1_4311 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2669 g T a) (Nat.mul (Nat.succ (nat_lit 524287)) ec96553_3747_1_1892) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2715 g T a ec96553_3747_1_1892 Bool.false (nat_lit 524287) (ec96553_3747_1_4291 g T a)

theorem ec96553_3747_1_4316 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @Eq.{1} Real (ec96553_3747_1_559 g) (ec96553_3747_1_246 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2669 g T a) (Nat.add ec96553_3747_1_1459 ec96553_3747_1_1942) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_3081 g T a (ec96553_3747_1_3916 g T a)

theorem ec96553_3747_1_4318 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2536 g T a) (Nat.add ec96553_3747_1_1736 ec96553_3747_1_1648) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_3386 g T a (ec96553_3747_1_3615 g T a)

theorem ec96553_3747_1_4331 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2669 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec96553_3747_1_91 g) (ec96553_3747_1_154 T))) (Nat.add ec96553_3747_1_1323 ec96553_3747_1_1260) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_3486 g T a (ec96553_3747_1_3548 g T a)

theorem ec96553_3747_1_4340 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2536 g T a) (Nat.add ec96553_3747_1_1848 ec96553_3747_1_1528) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_3076 g T a (ec96553_3747_1_3943 g T a)

theorem ec96553_3747_1_4358 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2669 g T a) (ec96553_3747_1_395 g T) ec96553_3747_1_872 → @Eq.{1} Real (ec96553_3747_1_395 g T) (ec96553_3747_1_294 g T) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2669 g T a) (Nat.add ec96553_3747_1_1866 ec96553_3747_1_872) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2690 g T a (ec96553_3747_1_294 g T) (ec96553_3747_1_395 g T) ec96553_3747_1_1866 ec96553_3747_1_872 (ec96553_3747_1_4331 g T a)

theorem ec96553_3747_1_4371 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @LT.lt.{0} Real Real.instLT (ec96553_3747_1_781 g T) (ec96553_3747_1_799 g T a) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2536 g T a) (Nat.add ec96553_3747_1_899 ec96553_3747_1_1558) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_3189 g T a (ec96553_3747_1_3903 g T a)

theorem ec96553_3747_1_4375 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2669 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec96553_3747_1_162 ec96553_3747_1_93)) (Nat.add ec96553_3747_1_1408 ec96553_3747_1_1150) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_3373 g T a (ec96553_3747_1_3737 g T a)

theorem ec96553_3747_1_4400 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2669 g T a) ec96553_3747_1_98 ec96553_3747_1_1125 → @Eq.{1} Real ec96553_3747_1_98 ec96553_3747_1_299 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2669 g T a) (Nat.add ec96553_3747_1_1867 ec96553_3747_1_1125) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2690 g T a ec96553_3747_1_299 ec96553_3747_1_98 ec96553_3747_1_1867 ec96553_3747_1_1125 (ec96553_3747_1_4375 g T a)

theorem ec96553_3747_1_4443 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @Eq.{1} Real ec96553_3747_1_89 ec96553_3747_1_468 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2669 g T a) (Nat.add ec96553_3747_1_992 ec96553_3747_1_1372) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_3979 g T a (ec96553_3747_1_3271 g T a)

theorem ec96553_3747_1_4446 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2669 g T a) (Nat.add ec96553_3747_1_992 ec96553_3747_1_1372) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_4443 g T a (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.true)

theorem ec96553_3747_1_4453 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @LT.lt.{0} Real Real.instLT (ec96553_3747_1_1331 g T) (ec96553_3747_1_1191 g T a) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2669 g T a) (Nat.add ec96553_3747_1_1210 ec96553_3747_1_1233) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_3695 g T a (ec96553_3747_1_3600 g T a)

theorem ec96553_3747_1_4454 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2669 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec96553_3747_1_997 g T a) (ec96553_3747_1_159 g T)) (Nat.add ec96553_3747_1_1364 ec96553_3747_1_1031) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_3383 g T a (ec96553_3747_1_3893 g T a)

theorem ec96553_3747_1_4466 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2669 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec96553_3747_1_395 g T) (ec96553_3747_1_713 g))) (Nat.add ec96553_3747_1_885 ec96553_3747_1_1412) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_4133 g T a (ec96553_3747_1_3162 g T a)

theorem ec96553_3747_1_4470 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2669 g T a) (Nat.mul (Nat.succ (nat_lit 517996543)) ec96553_3747_1_1798) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2715 g T a ec96553_3747_1_1798 Bool.false (nat_lit 517996543) (ec96553_3747_1_4446 g T a)

theorem ec96553_3747_1_4476 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2669 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec96553_3747_1_800 g T a) ec96553_3747_1_164) (Nat.add ec96553_3747_1_1391 ec96553_3747_1_906) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_3256 g T a (ec96553_3747_1_4043 g T a)

theorem ec96553_3747_1_4486 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2669 g T a) (ec96553_3747_1_979 g T) ec96553_3747_1_1529 → @Eq.{1} Real (ec96553_3747_1_979 g T) (ec96553_3747_1_916 g T) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2669 g T a) (Nat.add ec96553_3747_1_1766 ec96553_3747_1_1529) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2690 g T a (ec96553_3747_1_916 g T) (ec96553_3747_1_979 g T) ec96553_3747_1_1766 ec96553_3747_1_1529 (ec96553_3747_1_4466 g T a)

theorem ec96553_3747_1_4491 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @LE.le.{0} Real Real.instLE ec96553_3747_1_638 (ec96553_3747_1_83 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2669 g T a) (Nat.add ec96553_3747_1_1107 ec96553_3747_1_1287) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_3867 g T a (ec96553_3747_1_3498 g T a)

theorem ec96553_3747_1_4492 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2669 g T a) ec96553_3747_1_2303 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2669 g T a) (Nat.add ec96553_3747_1_1813 ec96553_3747_1_2303) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2693 g T a ec96553_3747_1_1813 ec96553_3747_1_2303 Bool.false Bool.false (ec96553_3747_1_4470 g T a)

theorem ec96553_3747_1_4525 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @Eq.{1} Real (ec96553_3747_1_979 g T) (ec96553_3747_1_916 g T) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2669 g T a) (Nat.add ec96553_3747_1_1766 ec96553_3747_1_1529) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_4486 g T a (ec96553_3747_1_2676 g T a ec96553_3747_1_809 (ec96553_3747_1_979 g T) (ec96553_3747_1_2646 g T a) (ec96553_3747_1_2681 g T a))

theorem ec96553_3747_1_4576 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @LE.le.{0} Real Real.instLE ec96553_3747_1_226 (ec96553_3747_1_154 T) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2669 g T a) (Nat.add ec96553_3747_1_943 ec96553_3747_1_1271) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_4054 g T a (ec96553_3747_1_3544 g T a)

theorem ec96553_3747_1_4579 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → ∀ (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2669 g T a) (Nat.add ec96553_3747_1_943 ec96553_3747_1_1271) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) (a : Bool) ↦ ec96553_3747_1_4576 g T a (ec96553_3747_1_2139 T hT)

theorem ec96553_3747_1_4591 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @Eq.{1} Real ec96553_3747_1_638 ec96553_3747_1_98 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2669 g T a) (Nat.add ec96553_3747_1_1141 ec96553_3747_1_1099) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_3825 g T a (ec96553_3747_1_3835 g T a)

theorem ec96553_3747_1_4593 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2669 g T a) (Nat.add ec96553_3747_1_1141 ec96553_3747_1_1099) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_4591 g T a ec96553_3747_1_1050

theorem ec96553_3747_1_4598 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → ∀ (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2669 g T a) (Nat.mul (Nat.succ (nat_lit 524287)) ec96553_3747_1_1698) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) (a : Bool) ↦ ec96553_3747_1_2715 g T a ec96553_3747_1_1698 Bool.false (nat_lit 524287) (ec96553_3747_1_4579 g T hT a)

theorem ec96553_3747_1_4608 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2669 g T a) (Nat.mul (Nat.succ (nat_lit 51904511)) ec96553_3747_1_1705) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2715 g T a ec96553_3747_1_1705 Bool.false (nat_lit 51904511) (ec96553_3747_1_4593 g T a)

theorem ec96553_3747_1_4613 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2669 g T a) ec96553_3747_1_2133 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2669 g T a) (Nat.add ec96553_3747_1_1720 ec96553_3747_1_2133) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2693 g T a ec96553_3747_1_1720 ec96553_3747_1_2133 Bool.false Bool.false (ec96553_3747_1_4608 g T a)

theorem ec96553_3747_1_4644 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2536 g T a) (Nat.add ec96553_3747_1_1945 ec96553_3747_1_1686) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_4261 g T a (ec96553_3747_1_3518 g T a)

theorem ec96553_3747_1_4645 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2536 g T a) ec96553_3747_1_2306 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2536 g T a) (Nat.add ec96553_3747_1_2260 ec96553_3747_1_2306) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2546 g T a ec96553_3747_1_2260 ec96553_3747_1_2306 Bool.false Bool.false (ec96553_3747_1_4644 g T a)

theorem ec96553_3747_1_4667 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2669 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec96553_3747_1_558 g T a) ec96553_3747_1_489) (Nat.add ec96553_3747_1_952 ec96553_3747_1_1029) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_4019 g T a (ec96553_3747_1_3969 g T a)

theorem ec96553_3747_1_4675 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @Eq.{1} Real ec96553_3747_1_468 ec96553_3747_1_164 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2669 g T a) (Nat.add ec96553_3747_1_900 ec96553_3747_1_986) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_4100 g T a (ec96553_3747_1_3938 g T a)

theorem ec96553_3747_1_4680 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2669 g T a) (Nat.add ec96553_3747_1_900 ec96553_3747_1_986) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_4675 g T a ec96553_3747_1_586

theorem ec96553_3747_1_4685 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2669 g T a) (Nat.mul (Nat.succ (nat_lit 1720770559)) ec96553_3747_1_1609) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2715 g T a ec96553_3747_1_1609 Bool.false (nat_lit 1720770559) (ec96553_3747_1_4680 g T a)

theorem ec96553_3747_1_4692 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @Eq.{1} Real (ec96553_3747_1_997 g T a) (ec96553_3747_1_907 g T a) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2669 g T a) (Nat.add ec96553_3747_1_1354 ec96553_3747_1_1767) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_3388 g T a (ec96553_3747_1_4476 g T a)

theorem ec96553_3747_1_4694 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2669 g T a) (Nat.add ec96553_3747_1_1354 ec96553_3747_1_1767) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_4692 g T a (ec96553_3747_1_910 g T a)

theorem ec96553_3747_1_4697 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2669 g T a) ec96553_3747_1_1906 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2669 g T a) (Nat.add ec96553_3747_1_1622 ec96553_3747_1_1906) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2693 g T a ec96553_3747_1_1622 ec96553_3747_1_1906 Bool.false Bool.false (ec96553_3747_1_4685 g T a)

theorem ec96553_3747_1_4702 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2669 g T a) (Nat.mul (Nat.succ (nat_lit 7)) ec96553_3747_1_2131) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2715 g T a ec96553_3747_1_2131 Bool.false (nat_lit 7) (ec96553_3747_1_4694 g T a)

theorem ec96553_3747_1_4730 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @Eq.{1} Real ec96553_3747_1_98 ec96553_3747_1_299 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2669 g T a) (Nat.add ec96553_3747_1_1867 ec96553_3747_1_1125) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_4400 g T a (ec96553_3747_1_3791 g T a)

theorem ec96553_3747_1_4732 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2669 g T a) (Nat.add ec96553_3747_1_1867 ec96553_3747_1_1125) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_4730 g T a ec96553_3747_1_338

theorem ec96553_3747_1_4739 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @Eq.{1} Real (ec96553_3747_1_1191 g T a) (ec96553_3747_1_1118 g T a) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2669 g T a) (Nat.add ec96553_3747_1_1248 ec96553_3747_1_1792) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_3641 g T a (ec96553_3747_1_4454 g T a)

theorem ec96553_3747_1_4742 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2669 g T a) (Nat.add ec96553_3747_1_1248 ec96553_3747_1_1792) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_4739 g T a (ec96553_3747_1_1119 g T a)

theorem ec96553_3747_1_4746 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2669 g T a) (Nat.add ec96553_3747_1_978 ec96553_3747_1_1012) (Bool.or Bool.true Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_4194 g T a (ec96553_3747_1_4130 g T a)

theorem ec96553_3747_1_4751 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2669 g T a) (Nat.mul (Nat.succ (nat_lit 51904511)) ec96553_3747_1_2125) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2715 g T a ec96553_3747_1_2125 Bool.false (nat_lit 51904511) (ec96553_3747_1_4732 g T a)

theorem ec96553_3747_1_4754 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2669 g T a) (Nat.mul (Nat.succ (nat_lit 7)) ec96553_3747_1_2111) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2715 g T a ec96553_3747_1_2111 Bool.false (nat_lit 7) (ec96553_3747_1_4742 g T a)

theorem ec96553_3747_1_4765 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2669 g T a) ec96553_3747_1_2141 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2669 g T a) (Nat.add ec96553_3747_1_2122 ec96553_3747_1_2141) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2693 g T a ec96553_3747_1_2122 ec96553_3747_1_2141 Bool.false Bool.false (ec96553_3747_1_4754 g T a)

theorem ec96553_3747_1_4770 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2536 g T a) (Nat.add ec96553_3747_1_1510 ec96553_3747_1_2188) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_3991 g T a (ec96553_3747_1_4340 g T a)

theorem ec96553_3747_1_4772 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @LT.lt.{0} Real Real.instLT (ec96553_3747_1_584 g T a) (ec96553_3747_1_629 g T a) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2669 g T a) (Nat.add ec96553_3747_1_991 ec96553_3747_1_1855) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_4061 g T a (ec96553_3747_1_4307 g T a)

theorem ec96553_3747_1_4777 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2669 g T a) (Nat.add ec96553_3747_1_991 ec96553_3747_1_1855) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_4772 g T a (ec96553_3747_1_1121 g T a)

theorem ec96553_3747_1_4785 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2669 g T a) (Nat.mul (Nat.succ (nat_lit 7)) ec96553_3747_1_2097) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2715 g T a ec96553_3747_1_2097 Bool.true (nat_lit 7) (ec96553_3747_1_4777 g T a)

theorem ec96553_3747_1_4795 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2669 g T a) ec96553_3747_1_1905 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2669 g T a) (Nat.add ec96553_3747_1_2105 ec96553_3747_1_1905) (Bool.or Bool.true Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2693 g T a ec96553_3747_1_2105 ec96553_3747_1_1905 Bool.true Bool.false (ec96553_3747_1_4785 g T a)

theorem ec96553_3747_1_4799 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @Eq.{1} Real (ec96553_3747_1_395 g T) (ec96553_3747_1_294 g T) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2669 g T a) (Nat.add ec96553_3747_1_1866 ec96553_3747_1_872) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_4358 g T a (ec96553_3747_1_4084 g T a)

theorem ec96553_3747_1_4873 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @LE.le.{0} Real Real.instLE (ec96553_3747_1_781 g T) (ec96553_3747_1_799 g T a) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2669 g T a) (Nat.add ec96553_3747_1_1075 ec96553_3747_1_1636) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_3907 g T a (ec96553_3747_1_4667 g T a)

theorem ec96553_3747_1_4929 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2669 g T a) (Nat.add ec96553_3747_1_1622 ec96553_3747_1_1906) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_4697 g T a (ec96553_3747_1_4311 g T a)

theorem ec96553_3747_1_4932 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2669 g T a) ec96553_3747_1_2364 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2669 g T a) (Nat.add ec96553_3747_1_2232 ec96553_3747_1_2364) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2693 g T a ec96553_3747_1_2232 ec96553_3747_1_2364 Bool.false Bool.false (ec96553_3747_1_4929 g T a)

theorem ec96553_3747_1_4936 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2536 g T a) (Nat.add ec96553_3747_1_1532 ec96553_3747_1_2286) (Bool.or Bool.true Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_4168 g T a (ec96553_3747_1_4770 g T a)

theorem ec96553_3747_1_4940 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2536 g T a) ec96553_3747_1_2495 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2536 g T a) (Nat.add ec96553_3747_1_2366 ec96553_3747_1_2495) (Bool.or Bool.true Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2546 g T a ec96553_3747_1_2366 ec96553_3747_1_2495 Bool.true Bool.false (ec96553_3747_1_4936 g T a)

theorem ec96553_3747_1_4973 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2669 g T a) (Nat.add ec96553_3747_1_1720 ec96553_3747_1_2133) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_4613 g T a (ec96553_3747_1_4751 g T a)

theorem ec96553_3747_1_4992 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2669 g T a) (Nat.add ec96553_3747_1_2122 ec96553_3747_1_2141) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_4765 g T a (ec96553_3747_1_4702 g T a)

theorem ec96553_3747_1_5057 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2669 g T a) (Nat.add ec96553_3747_1_2232 ec96553_3747_1_2364) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_4932 g T a (ec96553_3747_1_4992 g T a)

theorem ec96553_3747_1_5117 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2674 g T a) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2674 g T a) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2674 g T a) (Nat.add k l) (Bool.or s t) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2714 g T a

theorem ec96553_3747_1_5145 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2674 g T a) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2674 g T a) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2674 g T a) (Nat.add k l) (Bool.or s t) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_5117 g T a

@[reducible] noncomputable def ec96553_4398_1_78 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_4398_1_63

@[reducible] noncomputable def ec96553_4398_1_103 :
    Nat :=
  ec96553_4398_1_78 (nat_lit 1)

end OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement
end
end
end


