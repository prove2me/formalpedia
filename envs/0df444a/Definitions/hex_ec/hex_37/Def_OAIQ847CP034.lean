-- Prove2me | Definitions.hex_ec.hex_37.Def_OAIQ847CP034
-- name    : OAIQ847CP034
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-17T22:32:26.714632+00:00
-- url     : https://prove2.me/theorems/ec373c25-a446-5167-a725-002bc508069e
-- title:
--   Definitions bundle OAIQ847CP034 of the split of OpenAI, Curve-period approximation and subspace results (openai/math family 382, Lean-only)
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.Transcendence.CurvePeriods.irrationality_exponent`, `OAI.NumberTheory.Transcendence.CurvePeriods.polynomial_approximation`, `OAI.NumberTheory.Transcendence.CurvePeriods.simultaneous_approximation`, `OAI.NumberTheory.Transcendence.CurvePeriods.projective_subspace`, `OAI.NumberTheory.Transcendence.CurvePeriods.integer_subspace`, `OAI.NumberTheory.Transcendence.CurvePeriods.PiApproximation.polynomial_approximation` and `OAI.NumberTheory.Transcendence.CurvePeriods.PiApproximation.simultaneous_approximation`, carved from OpenAI's openai/math development (OpenAI, *Curve-period approximation and subspace results (openai/math family 382, Lean-only)*, OpenAI Math Release, December 12, 2026, result family 382, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 562 declarations of OpenAI's Lean: 562 definitions. The definitions and types are `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_1318`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_1326`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_1328`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_1329`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_1331`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_1334`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_1336`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_1338`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_1341`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_1346`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_1347`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_1350`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_1351`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_1355`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_1356`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_1363`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_1367`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_1378`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_1382`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_1385`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_1398`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_1399`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_1401`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_1402`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_1403`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_1404`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_1418`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_1419`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_1421`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_1432`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_1433`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_1436`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_1445`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_1453`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_1460`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_1471`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_1474`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_1488`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_1490`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_1499` and 522 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`Transcendence_MixedTate_LoopD_Scales`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/MixedTate/LoopD/Scales.lean).
--
--   **Imports.** It imports the bundles `OAIQ847CP028`, `OAIQ847CP029` and `OAIQ847CP030` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ847CP037` and `OAIQ847CP038`.
-- source:
--   OpenAI, Curve-period approximation and subspace results (openai/math family 382, Lean-only), OpenAI Math Release, December 12, 2026, https://github.com/openai/math (result family 382; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/docs/382.md; Apache License 2.0); definitions carved from lean/OAI/NumberTheory at commit 0a7d702

import Lean
import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.Analysis.Normed.Field.WithAbs
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.Nullstellensatz
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Finsupp.Option
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.List.Nodup
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Real.Basic
import Mathlib.Data.Sym.Card
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.LinearAlgebra.Matrix.Action
import Mathlib.LinearAlgebra.Matrix.Dual
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.TensorProduct.Matrix
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.NumberTheory.ClassNumber.AdmissibleAbs
import Mathlib.NumberTheory.ClassNumber.Finite
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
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
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RamificationInertia.Ramification
import Mathlib.RingTheory.Valuation.Integral
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.IrreducibleDef
import Mathlib.Topology.Algebra.Group.Matrix
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Instances.AddCircle.Defs
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Instances.ZMod
import Definitions.hex_fc.hex_80.Def_OAIQ847CP028
import Definitions.hex_d9.hex_9e.Def_OAIQ847CP029
import Definitions.hex_d2.hex_d7.Def_OAIQ847CP030

section
-- module Solutions.OAIQ847CP.Transcendence_MixedTate_LoopD_Scales
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Scalar bookkeeping for LoopD

Uses the shared `scl` tactic to verify the rather generous scale choices.
-/

namespace OAI.NumberTheory.Transcendence.LoopD

open Mobile PolyAction Filter

namespace Engine

@[reducible] noncomputable def ec53842_1252_1_756 :
    Nat :=
  ec53842_1252_1_573 (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_883 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_736

@[reducible] noncomputable def ec53842_1252_1_964 :
    Nat → Nat :=
  Nat.add ec53842_1252_1_756

@[reducible] noncomputable def ec53842_1252_1_1318 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_1041

@[reducible] noncomputable def ec53842_1252_1_1326 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_1081

@[reducible] noncomputable def ec53842_1252_1_1328 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_1099

@[reducible] noncomputable def ec53842_1252_1_1329 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_1114

@[reducible] noncomputable def ec53842_1252_1_1331 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_1104

@[reducible] noncomputable def ec53842_1252_1_1334 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_1060

@[reducible] noncomputable def ec53842_1252_1_1336 :
    Nat → Nat :=
  Nat.add ec53842_1252_1_1097

@[reducible] noncomputable def ec53842_1252_1_1338 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_1041

@[reducible] noncomputable def ec53842_1252_1_1341 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_1114

@[reducible] noncomputable def ec53842_1252_1_1346 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_1081

@[reducible] noncomputable def ec53842_1252_1_1347 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_1034

@[reducible] noncomputable def ec53842_1252_1_1350 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_1060

@[reducible] noncomputable def ec53842_1252_1_1351 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_1034

@[reducible] noncomputable def ec53842_1252_1_1355 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_1099

@[reducible] noncomputable def ec53842_1252_1_1356 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_1104

@[reducible] noncomputable def ec53842_1252_1_1363 :
    Nat :=
  Nat.mul (nat_lit 69) ec53842_1252_1_1100

@[reducible] noncomputable def ec53842_1252_1_1367 :
    Nat :=
  Nat.add ec53842_1252_1_1122 (nat_lit 0)

@[reducible] noncomputable def ec53842_1252_1_1378 :
    Nat :=
  Nat.add ec53842_1252_1_1037 (nat_lit 0)

@[reducible] noncomputable def ec53842_1252_1_1382 :
    Nat :=
  Nat.mul (nat_lit 297) ec53842_1252_1_1051

@[reducible] noncomputable def ec53842_1252_1_1385 :
    Nat :=
  Nat.add (nat_lit 0) ec53842_1252_1_1011

@[reducible] noncomputable def ec53842_1252_1_1398 :
    Nat :=
  Nat.mul (nat_lit 20493) ec53842_1252_1_1017

@[reducible] noncomputable def ec53842_1252_1_1399 :
    Nat :=
  Nat.mul (nat_lit 5) ec53842_1252_1_1131

@[reducible] noncomputable def ec53842_1252_1_1401 :
    Nat :=
  Nat.add (nat_lit 0) ec53842_1252_1_1018

@[reducible] noncomputable def ec53842_1252_1_1402 :
    Nat :=
  ec53842_1252_1_1355 (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_1403 :
    Nat :=
  ec53842_1252_1_1350 (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_1404 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec53842_1252_1_1038

@[reducible] noncomputable def ec53842_1252_1_1418 :
    Nat :=
  Nat.mul (nat_lit 1208925819614629173657600) ec53842_1252_1_1008

@[reducible] noncomputable def ec53842_1252_1_1419 :
    Nat :=
  ec53842_1252_1_990 ec53842_1252_1_211

@[reducible] noncomputable def ec53842_1252_1_1421 :
    Nat :=
  ec53842_1252_1_1356 (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_1432 :
    Nat :=
  ec53842_1252_1_971 ec53842_1252_1_264

@[reducible] noncomputable def ec53842_1252_1_1433 :
    Nat :=
  Nat.mul (nat_lit 137437904896) ec53842_1252_1_1030

@[reducible] noncomputable def ec53842_1252_1_1436 :
    Nat :=
  ec53842_1252_1_1318 (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_1445 :
    Nat :=
  Nat.mul (nat_lit 200) ec53842_1252_1_1101

@[reducible] noncomputable def ec53842_1252_1_1453 :
    Nat :=
  Nat.mul (nat_lit 1160598617588855897597928275968) ec53842_1252_1_1082

@[reducible] noncomputable def ec53842_1252_1_1460 :
    Nat :=
  ec53842_1252_1_1334 (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_1471 :
    Nat :=
  ec53842_1252_1_1331 (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_1474 :
    Nat :=
  ec53842_1252_1_918 ec53842_1252_1_8

@[reducible] noncomputable def ec53842_1252_1_1488 :
    Nat :=
  Nat.mul (nat_lit 687189524480000) ec53842_1252_1_1042

@[reducible] noncomputable def ec53842_1252_1_1490 :
    Nat :=
  ec53842_1252_1_978 ec53842_1252_1_231

@[reducible] noncomputable def ec53842_1252_1_1499 :
    Nat :=
  Nat.mul (nat_lit 100) ec53842_1252_1_1032

@[reducible] noncomputable def ec53842_1252_1_1511 :
    Nat :=
  ec53842_1252_1_950 ec53842_1252_1_10

@[reducible] noncomputable def ec53842_1252_1_1521 :
    Nat :=
  ec53842_1252_1_862 ec53842_1252_1_12

@[reducible] noncomputable def ec53842_1252_1_1529 :
    Nat :=
  Nat.mul (nat_lit 10) ec53842_1252_1_1116

@[reducible] noncomputable def ec53842_1252_1_1539 :
    Nat :=
  ec53842_1252_1_1338 (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_1553 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278458516699086880) ec53842_1252_1_1094

@[reducible] noncomputable def ec53842_1252_1_1554 :
    Nat :=
  Nat.mul (nat_lit 712291477573808947200) ec53842_1252_1_1029

@[reducible] noncomputable def ec53842_1252_1_1557 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec53842_1252_1_1014

@[reducible] noncomputable def ec53842_1252_1_1559 :
    Nat :=
  ec53842_1252_1_882 ec53842_1252_1_264

@[reducible] noncomputable def ec53842_1252_1_1564 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec53842_1252_1_1102

@[reducible] noncomputable def ec53842_1252_1_1565 :
    Nat :=
  ec53842_1252_1_937 ec53842_1252_1_62

@[reducible] noncomputable def ec53842_1252_1_1569 :
    Nat :=
  Nat.mul (nat_lit 69) ec53842_1252_1_1105

@[reducible] noncomputable def ec53842_1252_1_1572 :
    Nat :=
  ec53842_1252_1_901 ec53842_1252_1_108

@[reducible] noncomputable def ec53842_1252_1_1576 :
    Nat :=
  ec53842_1252_1_962 ec53842_1252_1_265

@[reducible] noncomputable def ec53842_1252_1_1578 :
    Nat :=
  ec53842_1252_1_903 ec53842_1252_1_209

@[reducible] noncomputable def ec53842_1252_1_1580 :
    Nat :=
  Nat.mul (nat_lit 9057254506496) ec53842_1252_1_1009

@[reducible] noncomputable def ec53842_1252_1_1581 :
    Nat :=
  ec53842_1252_1_1347 (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_1588 :
    Nat :=
  Nat.mul (nat_lit 5) ec53842_1252_1_1132

@[reducible] noncomputable def ec53842_1252_1_1599 :
    Nat :=
  ec53842_1252_1_1329 (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_1610 :
    Nat :=
  ec53842_1252_1_969 ec53842_1252_1_258

@[reducible] noncomputable def ec53842_1252_1_1615 :
    Nat :=
  ec53842_1252_1_973 ec53842_1252_1_224

@[reducible] noncomputable def ec53842_1252_1_1616 :
    Nat :=
  Nat.mul (nat_lit 132981840157609209102335999993) ec53842_1252_1_1080

@[reducible] noncomputable def ec53842_1252_1_1620 :
    Nat :=
  Nat.mul (nat_lit 6118537202798053708614940491776) ec53842_1252_1_1064

@[reducible] noncomputable def ec53842_1252_1_1621 :
    Nat :=
  ec53842_1252_1_986 ec53842_1252_1_276

@[reducible] noncomputable def ec53842_1252_1_1629 :
    Nat :=
  ec53842_1252_1_909 ec53842_1252_1_167

@[reducible] noncomputable def ec53842_1252_1_1630 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec53842_1252_1_1134

@[reducible] noncomputable def ec53842_1252_1_1634 :
    Nat :=
  Nat.add (nat_lit 0) ec53842_1252_1_1037

@[reducible] noncomputable def ec53842_1252_1_1642 :
    Nat :=
  ec53842_1252_1_947 ec53842_1252_1_231

@[reducible] noncomputable def ec53842_1252_1_1644 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec53842_1252_1_1090

@[reducible] noncomputable def ec53842_1252_1_1650 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 68) ec53842_1252_1_1086

@[reducible] noncomputable def ec53842_1252_1_1659 :
    Nat :=
  Nat.mul (nat_lit 2097152) ec53842_1252_1_1023

@[reducible] noncomputable def ec53842_1252_1_1662 :
    Nat :=
  ec53842_1252_1_871 ec53842_1252_1_3

@[reducible] noncomputable def ec53842_1252_1_1664 :
    Nat :=
  ec53842_1252_1_1341 (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_1669 :
    Nat :=
  ec53842_1252_1_1326 (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_1679 :
    Nat :=
  ec53842_1252_1_980 ec53842_1252_1_91

@[reducible] noncomputable def ec53842_1252_1_1694 :
    Nat :=
  ec53842_1252_1_946 ec53842_1252_1_14

@[reducible] noncomputable def ec53842_1252_1_1701 :
    Nat :=
  Nat.mul (nat_lit 3059268601399026854307470245888) ec53842_1252_1_1089

@[reducible] noncomputable def ec53842_1252_1_1706 :
    Nat :=
  Nat.mul (nat_lit 18446744073709551616) ec53842_1252_1_1053

@[reducible] noncomputable def ec53842_1252_1_1707 :
    Nat :=
  ec53842_1252_1_961 ec53842_1252_1_210

@[reducible] noncomputable def ec53842_1252_1_1710 :
    Nat :=
  ec53842_1252_1_995 ec53842_1252_1_217

@[reducible] noncomputable def ec53842_1252_1_1718 :
    Nat :=
  Nat.mul (nat_lit 1208925819614629173657600) ec53842_1252_1_1014

@[reducible] noncomputable def ec53842_1252_1_1736 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec53842_1252_1_1063

@[reducible] noncomputable def ec53842_1252_1_1761 :
    Nat :=
  ec53842_1252_1_949 ec53842_1252_1_224

@[reducible] noncomputable def ec53842_1252_1_1764 :
    Nat :=
  ec53842_1252_1_1328 (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_1765 :
    Nat :=
  ec53842_1252_1_883 ec53842_1252_1_210

@[reducible] noncomputable def ec53842_1252_1_1774 :
    Nat :=
  ec53842_1252_1_926 ec53842_1252_1_59

@[reducible] noncomputable def ec53842_1252_1_1779 :
    Nat :=
  ec53842_1252_1_894 ec53842_1252_1_241

@[reducible] noncomputable def ec53842_1252_1_1780 :
    Nat :=
  Nat.mul (nat_lit 9007130534215680) ec53842_1252_1_1048

@[reducible] noncomputable def ec53842_1252_1_1786 :
    Nat :=
  ec53842_1252_1_1346 (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_1793 :
    Nat :=
  ec53842_1252_1_979 ec53842_1252_1_149

@[reducible] noncomputable def ec53842_1252_1_1797 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 4357548938284538563865346042527738)) ec53842_1252_1_1012

@[reducible] noncomputable def ec53842_1252_1_1803 :
    Nat → Nat :=
  Nat.add ec53842_1252_1_1565

@[reducible] noncomputable def ec53842_1252_1_1808 :
    Nat :=
  ec53842_1252_1_80 ec53842_1252_1_1071

@[reducible] noncomputable def ec53842_1252_1_1815 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 6118537202798053708614940491773)) ec53842_1252_1_1031

@[reducible] noncomputable def ec53842_1252_1_1822 :
    Nat → Nat :=
  Nat.add ec53842_1252_1_1659

@[reducible] noncomputable def ec53842_1252_1_1832 :
    Nat :=
  ec53842_1252_1_937 ec53842_1252_1_519

@[reducible] noncomputable def ec53842_1252_1_1837 :
    Nat :=
  ec53842_1252_1_980 ec53842_1252_1_377

@[reducible] noncomputable def ec53842_1252_1_1838 :
    Nat :=
  ec53842_1252_1_899 ec53842_1252_1_472

@[reducible] noncomputable def ec53842_1252_1_1841 :
    Nat :=
  Nat.mul (nat_lit 7) ec53842_1252_1_1421

@[reducible] noncomputable def ec53842_1252_1_1842 :
    Nat :=
  ec53842_1252_1_1338 ec53842_1252_1_257

@[reducible] noncomputable def ec53842_1252_1_1845 :
    Nat :=
  ec53842_1252_1_918 ec53842_1252_1_552

@[reducible] noncomputable def ec53842_1252_1_1851 :
    Nat :=
  Nat.mul (nat_lit 2) ec53842_1252_1_1572

@[reducible] noncomputable def ec53842_1252_1_1854 :
    Nat :=
  ec53842_1252_1_1347 ec53842_1252_1_183

@[reducible] noncomputable def ec53842_1252_1_1860 :
    Nat :=
  Nat.mul (nat_lit 297) ec53842_1252_1_1599

@[reducible] noncomputable def ec53842_1252_1_1865 :
    Nat :=
  ec53842_1252_1_986 ec53842_1252_1_415

@[reducible] noncomputable def ec53842_1252_1_1867 :
    Nat :=
  ec53842_1252_1_882 ec53842_1252_1_476

@[reducible] noncomputable def ec53842_1252_1_1868 :
    Nat :=
  Nat.mul (nat_lit 100) ec53842_1252_1_1761

@[reducible] noncomputable def ec53842_1252_1_1869 :
    Nat :=
  ec53842_1252_1_978 ec53842_1252_1_404

@[reducible] noncomputable def ec53842_1252_1_1877 :
    Nat :=
  ec53842_1252_1_1326 ec53842_1252_1_233

@[reducible] noncomputable def ec53842_1252_1_1879 :
    Nat :=
  ec53842_1252_1_894 ec53842_1252_1_353

@[reducible] noncomputable def ec53842_1252_1_1885 :
    Nat :=
  ec53842_1252_1_946 ec53842_1252_1_479

@[reducible] noncomputable def ec53842_1252_1_1886 :
    Nat :=
  Nat.mul (nat_lit 65536) ec53842_1252_1_1576

@[reducible] noncomputable def ec53842_1252_1_1898 :
    Nat :=
  ec53842_1252_1_995 ec53842_1252_1_549

@[reducible] noncomputable def ec53842_1252_1_1901 :
    Nat :=
  ec53842_1252_1_947 ec53842_1252_1_404

@[reducible] noncomputable def ec53842_1252_1_1902 :
    Nat :=
  ec53842_1252_1_892 ec53842_1252_1_515

@[reducible] noncomputable def ec53842_1252_1_1906 :
    Nat :=
  ec53842_1252_1_891 ec53842_1252_1_498

@[reducible] noncomputable def ec53842_1252_1_1916 :
    Nat :=
  ec53842_1252_1_903 ec53842_1252_1_453

@[reducible] noncomputable def ec53842_1252_1_1918 :
    Nat :=
  ec53842_1252_1_883 ec53842_1252_1_437

@[reducible] noncomputable def ec53842_1252_1_1926 :
    Nat :=
  ec53842_1252_1_962 ec53842_1252_1_373

@[reducible] noncomputable def ec53842_1252_1_1930 :
    Nat :=
  Nat.mul (nat_lit 17709329492017454492155904) ec53842_1252_1_1786

@[reducible] noncomputable def ec53842_1252_1_1936 :
    Nat :=
  ec53842_1252_1_1328 ec53842_1252_1_323

@[reducible] noncomputable def ec53842_1252_1_1944 :
    Nat :=
  Nat.mul (nat_lit 270222923157004615680) ec53842_1252_1_1764

@[reducible] noncomputable def ec53842_1252_1_1954 :
    Nat :=
  ec53842_1252_1_926 ec53842_1252_1_444

@[reducible] noncomputable def ec53842_1252_1_1959 :
    Nat :=
  Nat.mul (nat_lit 1) ec53842_1252_1_1565

@[reducible] noncomputable def ec53842_1252_1_1960 :
    Nat :=
  Nat.mul (nat_lit 6400) ec53842_1252_1_1774

@[reducible] noncomputable def ec53842_1252_1_1968 :
    Nat :=
  ec53842_1252_1_1331 ec53842_1252_1_237

@[reducible] noncomputable def ec53842_1252_1_1969 :
    Nat :=
  ec53842_1252_1_1334 ec53842_1252_1_313

@[reducible] noncomputable def ec53842_1252_1_1973 :
    Nat :=
  ec53842_1252_1_1350 ec53842_1252_1_313

@[reducible] noncomputable def ec53842_1252_1_1976 :
    Nat :=
  ec53842_1252_1_909 ec53842_1252_1_443

@[reducible] noncomputable def ec53842_1252_1_1988 :
    Nat :=
  ec53842_1252_1_1356 ec53842_1252_1_237

@[reducible] noncomputable def ec53842_1252_1_1993 :
    Nat :=
  Nat.mul (nat_lit 1208925819614629173657600) ec53842_1252_1_1403

@[reducible] noncomputable def ec53842_1252_1_1995 :
    Nat :=
  ec53842_1252_1_1351 ec53842_1252_1_183

@[reducible] noncomputable def ec53842_1252_1_1996 :
    Nat :=
  ec53842_1252_1_973 ec53842_1252_1_420

@[reducible] noncomputable def ec53842_1252_1_2003 :
    Nat :=
  ec53842_1252_1_1318 ec53842_1252_1_257

@[reducible] noncomputable def ec53842_1252_1_2006 :
    Nat :=
  ec53842_1252_1_949 ec53842_1252_1_420

@[reducible] noncomputable def ec53842_1252_1_2008 :
    Nat :=
  Nat.mul (nat_lit 1208925819614629173657600) ec53842_1252_1_1765

@[reducible] noncomputable def ec53842_1252_1_2010 :
    Nat :=
  ec53842_1252_1_969 ec53842_1252_1_551

@[reducible] noncomputable def ec53842_1252_1_2011 :
    Nat :=
  ec53842_1252_1_950 ec53842_1252_1_348

@[reducible] noncomputable def ec53842_1252_1_2018 :
    Nat :=
  ec53842_1252_1_990 ec53842_1252_1_399

@[reducible] noncomputable def ec53842_1252_1_2033 :
    Nat :=
  ec53842_1252_1_1341 ec53842_1252_1_223

@[reducible] noncomputable def ec53842_1252_1_2034 :
    Nat :=
  Nat.mul (nat_lit 25) ec53842_1252_1_1581

@[reducible] noncomputable def ec53842_1252_1_2037 :
    Nat :=
  ec53842_1252_1_1329 ec53842_1252_1_223

@[reducible] noncomputable def ec53842_1252_1_2040 :
    Nat :=
  Nat.mul (nat_lit 594) ec53842_1252_1_1679

@[reducible] noncomputable def ec53842_1252_1_2044 :
    Nat :=
  Nat.mul (nat_lit 65536) ec53842_1252_1_1710

@[reducible] noncomputable def ec53842_1252_1_2050 :
    Nat :=
  ec53842_1252_1_971 ec53842_1252_1_476

@[reducible] noncomputable def ec53842_1252_1_2060 :
    Nat :=
  ec53842_1252_1_1346 ec53842_1252_1_233

@[reducible] noncomputable def ec53842_1252_1_2061 :
    Nat :=
  ec53842_1252_1_862 ec53842_1252_1_390

@[reducible] noncomputable def ec53842_1252_1_2066 :
    Nat :=
  ec53842_1252_1_868 ec53842_1252_1_479

@[reducible] noncomputable def ec53842_1252_1_2070 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278458516699086880) ec53842_1252_1_1553

@[reducible] noncomputable def ec53842_1252_1_2071 :
    Nat :=
  ec53842_1252_1_1355 ec53842_1252_1_323

@[reducible] noncomputable def ec53842_1252_1_2079 :
    Nat :=
  ec53842_1252_1_961 ec53842_1252_1_437

@[reducible] noncomputable def ec53842_1252_1_2081 :
    Nat :=
  ec53842_1252_1_871 ec53842_1252_1_350

@[reducible] noncomputable def ec53842_1252_1_2087 :
    Nat :=
  ec53842_1252_1_929 ec53842_1252_1_487

@[reducible] noncomputable def ec53842_1252_1_2088 :
    Nat :=
  ec53842_1252_1_979 ec53842_1252_1_547

@[reducible] noncomputable def ec53842_1252_1_2091 :
    Nat :=
  Nat.mul (nat_lit 7) ec53842_1252_1_1460

@[reducible] noncomputable def ec53842_1252_1_2097 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 68) ec53842_1252_1_1650

@[reducible] noncomputable def ec53842_1252_1_2102 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_2070

@[reducible] noncomputable def ec53842_1252_1_2112 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_2070

@[reducible] noncomputable def ec53842_1252_1_2113 :
    Nat :=
  ec53842_1252_1_222 ec53842_1252_1_1385

@[reducible] noncomputable def ec53842_1252_1_2116 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_2097

@[reducible] noncomputable def ec53842_1252_1_2124 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_2097

@[reducible] noncomputable def ec53842_1252_1_2125 :
    Nat → Nat :=
  Nat.add ec53842_1252_1_1832

@[reducible] noncomputable def ec53842_1252_1_2127 :
    Nat :=
  Nat.mul (nat_lit 65536) ec53842_1252_1_1926

@[reducible] noncomputable def ec53842_1252_1_2128 :
    Nat :=
  ec53842_1252_1_1351 ec53842_1252_1_455

@[reducible] noncomputable def ec53842_1252_1_2129 :
    Nat :=
  Nat.mul (nat_lit 65536) ec53842_1252_1_1898

@[reducible] noncomputable def ec53842_1252_1_2132 :
    Nat :=
  Nat.add (nat_lit 0) ec53842_1252_1_1854

@[reducible] noncomputable def ec53842_1252_1_2135 :
    Nat :=
  Nat.mul (nat_lit 1) ec53842_1252_1_1969

@[reducible] noncomputable def ec53842_1252_1_2136 :
    Nat :=
  Nat.mul (nat_lit 13298184015760920910233600000) ec53842_1252_1_2003

@[reducible] noncomputable def ec53842_1252_1_2137 :
    Nat :=
  Nat.mul (nat_lit 30001) ec53842_1252_1_1906

@[reducible] noncomputable def ec53842_1252_1_2140 :
    Nat :=
  ec53842_1252_1_1326 ec53842_1252_1_352

@[reducible] noncomputable def ec53842_1252_1_2146 :
    Nat :=
  Nat.mul (nat_lit 65536) ec53842_1252_1_2081

@[reducible] noncomputable def ec53842_1252_1_2159 :
    Nat :=
  Nat.mul (nat_lit 65536) ec53842_1252_1_2066

@[reducible] noncomputable def ec53842_1252_1_2165 :
    Nat :=
  ec53842_1252_1_2112 (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_2179 :
    Nat :=
  Nat.mul (nat_lit 138203136) ec53842_1252_1_1995

@[reducible] noncomputable def ec53842_1252_1_2184 :
    Nat :=
  Nat.mul (nat_lit 65536) ec53842_1252_1_1879

@[reducible] noncomputable def ec53842_1252_1_2186 :
    Nat :=
  ec53842_1252_1_2102 (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_2189 :
    Nat :=
  ec53842_1252_1_1356 ec53842_1252_1_512

@[reducible] noncomputable def ec53842_1252_1_2192 :
    Nat :=
  ec53842_1252_1_1355 ec53842_1252_1_383

@[reducible] noncomputable def ec53842_1252_1_2194 :
    Nat :=
  Nat.add ec53842_1252_1_795 ec53842_1252_1_795

@[reducible] noncomputable def ec53842_1252_1_2197 :
    Nat :=
  Nat.mul (nat_lit 7) ec53842_1252_1_1854

@[reducible] noncomputable def ec53842_1252_1_2199 :
    Nat :=
  ec53842_1252_1_1347 ec53842_1252_1_455

@[reducible] noncomputable def ec53842_1252_1_2207 :
    Nat :=
  ec53842_1252_1_1318 ec53842_1252_1_448

@[reducible] noncomputable def ec53842_1252_1_2208 :
    Nat :=
  ec53842_1252_1_1341 ec53842_1252_1_392

@[reducible] noncomputable def ec53842_1252_1_2214 :
    Nat :=
  Nat.mul (nat_lit 11000) ec53842_1252_1_1918

@[reducible] noncomputable def ec53842_1252_1_2216 :
    Nat :=
  Nat.mul (nat_lit 7) ec53842_1252_1_1842

@[reducible] noncomputable def ec53842_1252_1_2242 :
    Nat :=
  ec53842_1252_1_2124 (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_2255 :
    Nat :=
  ec53842_1252_1_1350 ec53842_1252_1_407

@[reducible] noncomputable def ec53842_1252_1_2259 :
    Nat :=
  ec53842_1252_1_1331 ec53842_1252_1_512

@[reducible] noncomputable def ec53842_1252_1_2263 :
    Nat :=
  Nat.mul (nat_lit 10) ec53842_1252_1_1845

@[reducible] noncomputable def ec53842_1252_1_2266 :
    Nat :=
  ec53842_1252_1_2116 (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_2285 :
    Nat :=
  Nat.mul (nat_lit 2) ec53842_1252_1_2018

@[reducible] noncomputable def ec53842_1252_1_2289 :
    Nat :=
  ec53842_1252_1_1346 ec53842_1252_1_352

@[reducible] noncomputable def ec53842_1252_1_2294 :
    Nat :=
  Nat.mul (nat_lit 65536) ec53842_1252_1_1902

@[reducible] noncomputable def ec53842_1252_1_2296 :
    Nat :=
  Nat.mul (nat_lit 128) ec53842_1252_1_2050

@[reducible] noncomputable def ec53842_1252_1_2298 :
    Nat :=
  ec53842_1252_1_1329 ec53842_1252_1_392

@[reducible] noncomputable def ec53842_1252_1_2303 :
    Nat :=
  ec53842_1252_1_1338 ec53842_1252_1_448

@[reducible] noncomputable def ec53842_1252_1_2309 :
    Nat :=
  Nat.mul (nat_lit 25) ec53842_1252_1_1865

@[reducible] noncomputable def ec53842_1252_1_2317 :
    Nat :=
  ec53842_1252_1_1334 ec53842_1252_1_407

@[reducible] noncomputable def ec53842_1252_1_2323 :
    Nat :=
  Nat.mul (nat_lit 2) ec53842_1252_1_1867

@[reducible] noncomputable def ec53842_1252_1_2328 :
    Nat :=
  Nat.mul (nat_lit 65536) ec53842_1252_1_1916

@[reducible] noncomputable def ec53842_1252_1_2330 :
    Nat :=
  Nat.mul (nat_lit 10) ec53842_1252_1_1973

@[reducible] noncomputable def ec53842_1252_1_2332 :
    Nat :=
  Nat.add (nat_lit 0) ec53842_1252_1_1988

@[reducible] noncomputable def ec53842_1252_1_2333 :
    Nat :=
  Nat.mul (nat_lit 1) ec53842_1252_1_1832

@[reducible] noncomputable def ec53842_1252_1_2335 :
    Nat :=
  Nat.mul (nat_lit 65536) ec53842_1252_1_1901

@[reducible] noncomputable def ec53842_1252_1_2365 :
    Nat :=
  ec53842_1252_1_1318 ec53842_1252_1_851

@[reducible] noncomputable def ec53842_1252_1_2367 :
    Nat :=
  ec53842_1252_1_1356 ec53842_1252_1_805

@[reducible] noncomputable def ec53842_1252_1_2371 :
    Nat :=
  ec53842_1252_1_1341 ec53842_1252_1_635

@[reducible] noncomputable def ec53842_1252_1_2383 :
    Nat :=
  ec53842_1252_1_1338 ec53842_1252_1_851

@[reducible] noncomputable def ec53842_1252_1_2394 :
    Nat :=
  Nat.mul (nat_lit 18446744073709551616) ec53842_1252_1_2165

@[reducible] noncomputable def ec53842_1252_1_2395 :
    Nat :=
  ec53842_1252_1_2112 ec53842_1252_1_68

@[reducible] noncomputable def ec53842_1252_1_2402 :
    Nat :=
  Nat.mul (nat_lit 10) ec53842_1252_1_2259

@[reducible] noncomputable def ec53842_1252_1_2406 :
    Nat :=
  ec53842_1252_1_2124 ec53842_1252_1_121

@[reducible] noncomputable def ec53842_1252_1_2418 :
    Nat :=
  Nat.add (nat_lit 0) ec53842_1252_1_2186

@[reducible] noncomputable def ec53842_1252_1_2419 :
    Nat :=
  ec53842_1252_1_1334 ec53842_1252_1_740

@[reducible] noncomputable def ec53842_1252_1_2420 :
    Nat :=
  ec53842_1252_1_1329 ec53842_1252_1_635

@[reducible] noncomputable def ec53842_1252_1_2438 :
    Nat :=
  Nat.mul (nat_lit 3) ec53842_1252_1_2298

@[reducible] noncomputable def ec53842_1252_1_2441 :
    Nat :=
  Nat.add ec53842_1252_1_2128 (nat_lit 0)

@[reducible] noncomputable def ec53842_1252_1_2446 :
    Nat :=
  ec53842_1252_1_1350 ec53842_1252_1_740

@[reducible] noncomputable def ec53842_1252_1_2447 :
    Nat :=
  ec53842_1252_1_1355 ec53842_1252_1_783

@[reducible] noncomputable def ec53842_1252_1_2450 :
    Nat :=
  Nat.add ec53842_1252_1_2289 (nat_lit 0)

@[reducible] noncomputable def ec53842_1252_1_2461 :
    Nat :=
  ec53842_1252_1_964 ec53842_1252_1_1037

@[reducible] noncomputable def ec53842_1252_1_2471 :
    Nat :=
  ec53842_1252_1_1351 ec53842_1252_1_718

@[reducible] noncomputable def ec53842_1252_1_2487 :
    Nat :=
  Nat.add (nat_lit 0) ec53842_1252_1_2254

@[reducible] noncomputable def ec53842_1252_1_2499 :
    Nat :=
  ec53842_1252_1_1347 ec53842_1252_1_718

@[reducible] noncomputable def ec53842_1252_1_2501 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec53842_1252_1_2186

@[reducible] noncomputable def ec53842_1252_1_2503 :
    Nat :=
  ec53842_1252_1_1326 ec53842_1252_1_703

@[reducible] noncomputable def ec53842_1252_1_2521 :
    Nat :=
  Nat.mul (nat_lit 1) ec53842_1252_1_2189

@[reducible] noncomputable def ec53842_1252_1_2522 :
    Nat :=
  ec53842_1252_1_2116 ec53842_1252_1_121

@[reducible] noncomputable def ec53842_1252_1_2523 :
    Nat :=
  ec53842_1252_1_2102 ec53842_1252_1_68

@[reducible] noncomputable def ec53842_1252_1_2524 :
    Nat :=
  ec53842_1252_1_1331 ec53842_1252_1_805

@[reducible] noncomputable def ec53842_1252_1_2532 :
    Nat :=
  ec53842_1252_1_2110 ec53842_1252_1_20

@[reducible] noncomputable def ec53842_1252_1_2534 :
    Nat :=
  ec53842_1252_1_2105 ec53842_1252_1_20

@[reducible] noncomputable def ec53842_1252_1_2536 :
    Nat :=
  ec53842_1252_1_1328 ec53842_1252_1_783

@[reducible] noncomputable def ec53842_1252_1_2562 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 1382020159)) ec53842_1252_1_2132

@[reducible] noncomputable def ec53842_1252_1_2564 :
    Nat :=
  ec53842_1252_1_311 ec53842_1252_1_2332

@[reducible] noncomputable def ec53842_1252_1_2570 :
    Nat :=
  ec53842_1252_1_2349 ec53842_1252_1_90

@[reducible] noncomputable def ec53842_1252_1_2574 :
    Nat :=
  ec53842_1252_1_2116 ec53842_1252_1_466

@[reducible] noncomputable def ec53842_1252_1_2575 :
    Nat :=
  Nat.mul (nat_lit 70) ec53842_1252_1_2477

@[reducible] noncomputable def ec53842_1252_1_2585 :
    Nat :=
  Nat.mul (nat_lit 70) ec53842_1252_1_2397

@[reducible] noncomputable def ec53842_1252_1_2604 :
    Nat :=
  ec53842_1252_1_2112 ec53842_1252_1_449

@[reducible] noncomputable def ec53842_1252_1_2605 :
    Nat :=
  ec53842_1252_1_2342 ec53842_1252_1_123

@[reducible] noncomputable def ec53842_1252_1_2606 :
    Nat :=
  Nat.add (nat_lit 0) ec53842_1252_1_2397

@[reducible] noncomputable def ec53842_1252_1_2614 :
    Nat :=
  Nat.mul (nat_lit 5) ec53842_1252_1_2523

@[reducible] noncomputable def ec53842_1252_1_2635 :
    Nat :=
  Nat.mul (nat_lit 64) ec53842_1252_1_2371

@[reducible] noncomputable def ec53842_1252_1_2637 :
    Nat :=
  Nat.mul (nat_lit 70) ec53842_1252_1_2362

@[reducible] noncomputable def ec53842_1252_1_2638 :
    Nat :=
  Nat.mul (nat_lit 10) ec53842_1252_1_2383

@[reducible] noncomputable def ec53842_1252_1_2643 :
    Nat :=
  Nat.mul (nat_lit 64) ec53842_1252_1_2499

@[reducible] noncomputable def ec53842_1252_1_2648 :
    Nat :=
  ec53842_1252_1_964 ec53842_1252_1_1378

@[reducible] noncomputable def ec53842_1252_1_2649 :
    Nat :=
  Nat.add (nat_lit 0) ec53842_1252_1_2447

@[reducible] noncomputable def ec53842_1252_1_2653 :
    Nat :=
  Nat.add ec53842_1252_1_1025 ec53842_1252_1_1018

@[reducible] noncomputable def ec53842_1252_1_2654 :
    Nat :=
  ec53842_1252_1_2102 ec53842_1252_1_449

@[reducible] noncomputable def ec53842_1252_1_2672 :
    Nat :=
  Nat.add ec53842_1252_1_1072 ec53842_1252_1_1128

@[reducible] noncomputable def ec53842_1252_1_2673 :
    Nat :=
  ec53842_1252_1_2352 ec53842_1252_1_262

@[reducible] noncomputable def ec53842_1252_1_2680 :
    Nat :=
  ec53842_1252_1_2344 ec53842_1252_1_114

@[reducible] noncomputable def ec53842_1252_1_2686 :
    Nat :=
  ec53842_1252_1_2347 ec53842_1252_1_114

@[reducible] noncomputable def ec53842_1252_1_2692 :
    Nat :=
  Nat.add (nat_lit 0) ec53842_1252_1_2477

@[reducible] noncomputable def ec53842_1252_1_2693 :
    Nat :=
  ec53842_1252_1_2105 ec53842_1252_1_391

@[reducible] noncomputable def ec53842_1252_1_2695 :
    Nat :=
  Nat.add (nat_lit 0) ec53842_1252_1_2453

@[reducible] noncomputable def ec53842_1252_1_2700 :
    Nat :=
  ec53842_1252_1_2351 ec53842_1252_1_123

@[reducible] noncomputable def ec53842_1252_1_2714 :
    Nat :=
  ec53842_1252_1_2124 ec53842_1252_1_466

@[reducible] noncomputable def ec53842_1252_1_2718 :
    Nat :=
  Nat.mul (nat_lit 70) ec53842_1252_1_2453

@[reducible] noncomputable def ec53842_1252_1_2719 :
    Nat :=
  Nat.mul (nat_lit 10) ec53842_1252_1_2471

@[reducible] noncomputable def ec53842_1252_1_2721 :
    Nat :=
  Nat.add (nat_lit 0) ec53842_1252_1_2362

@[reducible] noncomputable def ec53842_1252_1_2724 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 36146882006477412292362239999)) ec53842_1252_1_2487

@[reducible] noncomputable def ec53842_1252_1_2731 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 1208925819614629173657594)) ec53842_1252_1_2418

@[reducible] noncomputable def ec53842_1252_1_2743 :
    Nat :=
  ec53842_1252_1_207 ec53842_1252_1_2441

@[reducible] noncomputable def ec53842_1252_1_2753 :
    Nat :=
  ec53842_1252_1_2342 ec53842_1252_1_363

@[reducible] noncomputable def ec53842_1252_1_2757 :
    Nat :=
  ec53842_1252_1_2110 ec53842_1252_1_669

@[reducible] noncomputable def ec53842_1252_1_2762 :
    Nat :=
  Nat.mul (nat_lit 100) ec53842_1252_1_2686

@[reducible] noncomputable def ec53842_1252_1_2772 :
    Nat :=
  Nat.mul (nat_lit 1) ec53842_1252_1_2598

@[reducible] noncomputable def ec53842_1252_1_2774 :
    Nat :=
  ec53842_1252_1_2116 ec53842_1252_1_839

@[reducible] noncomputable def ec53842_1252_1_2789 :
    Nat :=
  ec53842_1252_1_1803 ec53842_1252_1_1097

@[reducible] noncomputable def ec53842_1252_1_2790 :
    Nat :=
  Nat.mul (nat_lit 8) ec53842_1252_1_2680

@[reducible] noncomputable def ec53842_1252_1_2791 :
    Nat :=
  Nat.add ec53842_1252_1_1550 ec53842_1252_1_1134

@[reducible] noncomputable def ec53842_1252_1_2799 :
    Nat :=
  Nat.add ec53842_1252_1_1044 ec53842_1252_1_1529

@[reducible] noncomputable def ec53842_1252_1_2803 :
    Nat :=
  ec53842_1252_1_1336 ec53842_1252_1_1565

@[reducible] noncomputable def ec53842_1252_1_2824 :
    Nat :=
  Nat.add (nat_lit 0) ec53842_1252_1_2714

@[reducible] noncomputable def ec53842_1252_1_2829 :
    Nat :=
  Nat.add ec53842_1252_1_1084 ec53842_1252_1_1588

@[reducible] noncomputable def ec53842_1252_1_2839 :
    Nat :=
  ec53842_1252_1_2102 ec53842_1252_1_675

@[reducible] noncomputable def ec53842_1252_1_2841 :
    Nat :=
  Nat.add ec53842_1252_1_1243 ec53842_1252_1_1399

@[reducible] noncomputable def ec53842_1252_1_2846 :
    Nat :=
  Nat.mul (nat_lit 2) ec53842_1252_1_2700

@[reducible] noncomputable def ec53842_1252_1_2857 :
    Nat :=
  ec53842_1252_1_2112 ec53842_1252_1_675

@[reducible] noncomputable def ec53842_1252_1_2861 :
    Nat :=
  ec53842_1252_1_2556 ec53842_1252_1_163

@[reducible] noncomputable def ec53842_1252_1_2864 :
    Nat :=
  Nat.mul (nat_lit 30000) ec53842_1252_1_2693

@[reducible] noncomputable def ec53842_1252_1_2866 :
    Nat :=
  Nat.mul (nat_lit 30000) ec53842_1252_1_2570

@[reducible] noncomputable def ec53842_1252_1_2872 :
    Nat :=
  ec53842_1252_1_2124 ec53842_1252_1_839

@[reducible] noncomputable def ec53842_1252_1_2879 :
    Nat :=
  ec53842_1252_1_2357 ec53842_1252_1_470

@[reducible] noncomputable def ec53842_1252_1_2880 :
    Nat :=
  Nat.mul (nat_lit 100) ec53842_1252_1_2605

@[reducible] noncomputable def ec53842_1252_1_2889 :
    Nat :=
  Nat.mul (nat_lit 100) ec53842_1252_1_2570

@[reducible] noncomputable def ec53842_1252_1_2896 :
    Nat :=
  Nat.mul (nat_lit 2) ec53842_1252_1_2711

@[reducible] noncomputable def ec53842_1252_1_2908 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 1807344100323870614618111999929)) ec53842_1252_1_2721

@[reducible] noncomputable def ec53842_1252_1_2909 :
    Nat → Nat :=
  Nat.add ec53842_1252_1_2872

@[reducible] noncomputable def ec53842_1252_1_2912 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 302231454903657293414399859)) ec53842_1252_1_2606

@[reducible] noncomputable def ec53842_1252_1_2914 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 30223145490365729341439859)) ec53842_1252_1_2692

@[reducible] noncomputable def ec53842_1252_1_2916 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 3614688200647741229236223999929)) ec53842_1252_1_2695

@[reducible] noncomputable def ec53842_1252_1_2920 :
    Nat → Nat :=
  Nat.add ec53842_1252_1_2841

@[reducible] noncomputable def ec53842_1252_1_2926 :
    Nat :=
  ec53842_1252_1_1336 ec53842_1252_1_1832

@[reducible] noncomputable def ec53842_1252_1_2933 :
    Nat :=
  ec53842_1252_1_2359 ec53842_1252_1_824

@[reducible] noncomputable def ec53842_1252_1_2938 :
    Nat :=
  ec53842_1252_1_2351 ec53842_1252_1_657

@[reducible] noncomputable def ec53842_1252_1_2939 :
    Nat :=
  Nat.add ec53842_1252_1_1490 ec53842_1252_1_1557

@[reducible] noncomputable def ec53842_1252_1_2943 :
    Nat :=
  Nat.mul (nat_lit 30000) ec53842_1252_1_2753

@[reducible] noncomputable def ec53842_1252_1_2945 :
    Nat :=
  Nat.add (nat_lit 0) ec53842_1252_1_2861

@[reducible] noncomputable def ec53842_1252_1_2948 :
    Nat :=
  Nat.add ec53842_1252_1_1694 ec53842_1252_1_1564

@[reducible] noncomputable def ec53842_1252_1_2962 :
    Nat :=
  Nat.add ec53842_1252_1_1779 ec53842_1252_1_1630

@[reducible] noncomputable def ec53842_1252_1_2963 :
    Nat :=
  ec53842_1252_1_2349 ec53842_1252_1_745

@[reducible] noncomputable def ec53842_1252_1_2967 :
    Nat :=
  ec53842_1252_1_2352 ec53842_1252_1_824

@[reducible] noncomputable def ec53842_1252_1_2969 :
    Nat :=
  ec53842_1252_1_2740 ec53842_1252_1_189

@[reducible] noncomputable def ec53842_1252_1_2970 :
    Nat :=
  ec53842_1252_1_1822 ec53842_1252_1_1527

@[reducible] noncomputable def ec53842_1252_1_2971 :
    Nat → Nat :=
  Nat.add ec53842_1252_1_2914

@[reducible] noncomputable def ec53842_1252_1_2980 :
    Nat :=
  ec53842_1252_1_2112 ec53842_1252_1_1094

@[reducible] noncomputable def ec53842_1252_1_2982 :
    Nat :=
  ec53842_1252_1_2124 ec53842_1252_1_1086

@[reducible] noncomputable def ec53842_1252_1_2988 :
    Nat :=
  Nat.mul (nat_lit 100) ec53842_1252_1_2887

@[reducible] noncomputable def ec53842_1252_1_2998 :
    Nat :=
  Nat.mul (nat_lit 65536) ec53842_1252_1_2857

@[reducible] noncomputable def ec53842_1252_1_3004 :
    Nat :=
  Nat.mul (nat_lit 8) ec53842_1252_1_2774

@[reducible] noncomputable def ec53842_1252_1_3015 :
    Nat :=
  ec53842_1252_1_2102 ec53842_1252_1_1094

@[reducible] noncomputable def ec53842_1252_1_3026 :
    Nat :=
  Nat.mul (nat_lit 1) ec53842_1252_1_2879

@[reducible] noncomputable def ec53842_1252_1_3042 :
    Nat → Nat :=
  Nat.add ec53842_1252_1_2916

@[reducible] noncomputable def ec53842_1252_1_3054 :
    Nat :=
  ec53842_1252_1_2116 ec53842_1252_1_1086

@[reducible] noncomputable def ec53842_1252_1_3065 :
    Nat :=
  ec53842_1252_1_2125 ec53842_1252_1_1097

@[reducible] noncomputable def ec53842_1252_1_3080 :
    Nat :=
  Nat.add ec53842_1252_1_1511 ec53842_1252_1_1404

@[reducible] noncomputable def ec53842_1252_1_3084 :
    Nat :=
  ec53842_1252_1_2556 ec53842_1252_1_356

@[reducible] noncomputable def ec53842_1252_1_3085 :
    Nat :=
  ec53842_1252_1_1336 ec53842_1252_1_1959

@[reducible] noncomputable def ec53842_1252_1_3089 :
    Nat :=
  Nat.add ec53842_1252_1_1629 ec53842_1252_1_1736

@[reducible] noncomputable def ec53842_1252_1_3094 :
    Nat :=
  ec53842_1252_1_2725 ec53842_1252_1_189

@[reducible] noncomputable def ec53842_1252_1_3098 :
    Nat :=
  Nat.add ec53842_1252_1_1610 ec53842_1252_1_1644

@[reducible] noncomputable def ec53842_1252_1_3153 :
    Nat :=
  ec53842_1252_1_26 ec53842_1252_1_2824

@[reducible] noncomputable def ec53842_1252_1_3186 :
    Nat :=
  ec53842_1252_1_2347 ec53842_1252_1_1214

@[reducible] noncomputable def ec53842_1252_1_3192 :
    Nat :=
  ec53842_1252_1_2742 ec53842_1252_1_394

@[reducible] noncomputable def ec53842_1252_1_3210 :
    Nat :=
  ec53842_1252_1_2344 ec53842_1252_1_1214

@[reducible] noncomputable def ec53842_1252_1_3217 :
    Nat :=
  ec53842_1252_1_2112 ec53842_1252_1_1553

@[reducible] noncomputable def ec53842_1252_1_3219 :
    Nat :=
  ec53842_1252_1_2359 ec53842_1252_1_1160

@[reducible] noncomputable def ec53842_1252_1_3221 :
    Nat :=
  ec53842_1252_1_1803 ec53842_1252_1_1832

@[reducible] noncomputable def ec53842_1252_1_3223 :
    Nat :=
  Nat.mul (nat_lit 100) ec53842_1252_1_2967

@[reducible] noncomputable def ec53842_1252_1_3225 :
    Nat :=
  Nat.add ec53842_1252_1_2214 ec53842_1252_1_1043

@[reducible] noncomputable def ec53842_1252_1_3236 :
    Nat :=
  Nat.add ec53842_1252_1_2194 ec53842_1252_1_1018

@[reducible] noncomputable def ec53842_1252_1_3249 :
    Nat :=
  ec53842_1252_1_2563 ec53842_1252_1_823

@[reducible] noncomputable def ec53842_1252_1_3251 :
    Nat :=
  Nat.mul (nat_lit 25000) ec53842_1252_1_3022

@[reducible] noncomputable def ec53842_1252_1_3252 :
    Nat :=
  Nat.add ec53842_1252_1_1615 ec53842_1252_1_2006

@[reducible] noncomputable def ec53842_1252_1_3256 :
    Nat :=
  Nat.mul (nat_lit 30000) ec53842_1252_1_2963

@[reducible] noncomputable def ec53842_1252_1_3267 :
    Nat :=
  ec53842_1252_1_2125 ec53842_1252_1_1565

@[reducible] noncomputable def ec53842_1252_1_3269 :
    Nat :=
  ec53842_1252_1_2725 ec53842_1252_1_381

@[reducible] noncomputable def ec53842_1252_1_3272 :
    Nat :=
  Nat.add ec53842_1252_1_1418 ec53842_1252_1_1976

@[reducible] noncomputable def ec53842_1252_1_3284 :
    Nat :=
  Nat.mul (nat_lit 90) ec53842_1252_1_2981

@[reducible] noncomputable def ec53842_1252_1_3287 :
    Nat :=
  ec53842_1252_1_2124 ec53842_1252_1_1650

@[reducible] noncomputable def ec53842_1252_1_3290 :
    Nat :=
  Nat.add ec53842_1252_1_1363 ec53842_1252_1_1868

@[reducible] noncomputable def ec53842_1252_1_3307 :
    Nat :=
  ec53842_1252_1_2102 ec53842_1252_1_1553

@[reducible] noncomputable def ec53842_1252_1_3314 :
    Nat :=
  Nat.add ec53842_1252_1_1554 ec53842_1252_1_1885

@[reducible] noncomputable def ec53842_1252_1_3316 :
    Nat :=
  Nat.add ec53842_1252_1_1706 ec53842_1252_1_1869

@[reducible] noncomputable def ec53842_1252_1_3332 :
    Nat :=
  Nat.mul (nat_lit 8) ec53842_1252_1_2933

@[reducible] noncomputable def ec53842_1252_1_3346 :
    Nat :=
  ec53842_1252_1_1822 ec53842_1252_1_1844

@[reducible] noncomputable def ec53842_1252_1_3351 :
    Nat :=
  ec53842_1252_1_2351 ec53842_1252_1_1270

@[reducible] noncomputable def ec53842_1252_1_3364 :
    Nat :=
  ec53842_1252_1_282 ec53842_1252_1_2970

@[reducible] noncomputable def ec53842_1252_1_3375 :
    Nat → Nat :=
  Nat.add ec53842_1252_1_3339

@[reducible] noncomputable def ec53842_1252_1_3381 :
    Nat :=
  Nat.add ec53842_1252_1_1930 ec53842_1252_1_1877

@[reducible] noncomputable def ec53842_1252_1_3382 :
    Nat :=
  ec53842_1252_1_2742 ec53842_1252_1_793

@[reducible] noncomputable def ec53842_1252_1_3386 :
    Nat :=
  Nat.mul (nat_lit 30000) ec53842_1252_1_3345

@[reducible] noncomputable def ec53842_1252_1_3402 :
    Nat :=
  ec53842_1252_1_2740 ec53842_1252_1_811

@[reducible] noncomputable def ec53842_1252_1_3448 :
    Nat :=
  ec53842_1252_1_2556 ec53842_1252_1_1303

@[reducible] noncomputable def ec53842_1252_1_3450 :
    Nat :=
  Nat.add ec53842_1252_1_2136 ec53842_1252_1_1539

@[reducible] noncomputable def ec53842_1252_1_3452 :
    Nat :=
  Nat.add ec53842_1252_1_1599 ec53842_1252_1_2208

@[reducible] noncomputable def ec53842_1252_1_3460 :
    Nat :=
  Nat.add ec53842_1252_1_2323 ec53842_1252_1_1432

@[reducible] noncomputable def ec53842_1252_1_3464 :
    Nat :=
  ec53842_1252_1_1803 ec53842_1252_1_2333

@[reducible] noncomputable def ec53842_1252_1_3478 :
    Nat :=
  Nat.add ec53842_1252_1_2008 ec53842_1252_1_2079

@[reducible] noncomputable def ec53842_1252_1_3480 :
    Nat :=
  Nat.add ec53842_1252_1_1944 ec53842_1252_1_2071

@[reducible] noncomputable def ec53842_1252_1_3536 :
    Nat :=
  Nat.add ec53842_1252_1_1382 ec53842_1252_1_2296

@[reducible] noncomputable def ec53842_1252_1_3574 :
    Nat :=
  ec53842_1252_1_282 ec53842_1252_1_3314

@[reducible] noncomputable def ec53842_1252_1_3579 :
    Nat :=
  ec53842_1252_1_282 ec53842_1252_1_3272

@[reducible] noncomputable def ec53842_1252_1_3580 :
    Nat :=
  ec53842_1252_1_104 ec53842_1252_1_3252

@[reducible] noncomputable def ec53842_1252_1_3584 :
    Nat :=
  ec53842_1252_1_282 ec53842_1252_1_3346

@[reducible] noncomputable def ec53842_1252_1_3594 :
    Nat :=
  ec53842_1252_1_282 ec53842_1252_1_3316

@[reducible] noncomputable def ec53842_1252_1_3607 :
    Nat :=
  Nat.add ec53842_1252_1_2365 ec53842_1252_1_1436

@[reducible] noncomputable def ec53842_1252_1_3640 :
    Nat :=
  Nat.add ec53842_1252_1_2179 ec53842_1252_1_2034

@[reducible] noncomputable def ec53842_1252_1_3656 :
    Nat :=
  ec53842_1252_1_3144 ec53842_1252_1_521

@[reducible] noncomputable def ec53842_1252_1_3678 :
    Nat :=
  ec53842_1252_1_3108 ec53842_1252_1_501

@[reducible] noncomputable def ec53842_1252_1_3696 :
    Nat :=
  Nat.mul (nat_lit 3) ec53842_1252_1_3382

@[reducible] noncomputable def ec53842_1252_1_3704 :
    Nat :=
  Nat.add ec53842_1252_1_2330 ec53842_1252_1_2091

@[reducible] noncomputable def ec53842_1252_1_3761 :
    Nat :=
  ec53842_1252_1_248 ec53842_1252_1_3536

@[reducible] noncomputable def ec53842_1252_1_3769 :
    Nat :=
  ec53842_1252_1_146 ec53842_1252_1_3460

@[reducible] noncomputable def ec53842_1252_1_3771 :
    Nat :=
  ec53842_1252_1_311 ec53842_1252_1_3450

@[reducible] noncomputable def ec53842_1252_1_3786 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 10999)) ec53842_1252_1_3478

@[reducible] noncomputable def ec53842_1252_1_3799 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 191)) ec53842_1252_1_3452

@[reducible] noncomputable def ec53842_1252_1_3806 :
    Nat :=
  Nat.add ec53842_1252_1_2317 ec53842_1252_1_2135

@[reducible] noncomputable def ec53842_1252_1_3827 :
    Nat :=
  Nat.mul (nat_lit 3) ec53842_1252_1_3678

@[reducible] noncomputable def ec53842_1252_1_3842 :
    Nat :=
  Nat.add ec53842_1252_1_1936 ec53842_1252_1_2536

@[reducible] noncomputable def ec53842_1252_1_3882 :
    Nat :=
  Nat.mul (nat_lit 2) ec53842_1252_1_3656

@[reducible] noncomputable def ec53842_1252_1_3891 :
    Nat :=
  Nat.add ec53842_1252_1_2402 ec53842_1252_1_1841

@[reducible] noncomputable def ec53842_1252_1_3911 :
    Nat :=
  ec53842_1252_1_3126 ec53842_1252_1_637

@[reducible] noncomputable def ec53842_1252_1_3924 :
    Nat :=
  Nat.add ec53842_1252_1_1993 ec53842_1252_1_2419

@[reducible] noncomputable def ec53842_1252_1_3927 :
    Nat :=
  ec53842_1252_1_2563 ec53842_1252_1_2017

@[reducible] noncomputable def ec53842_1252_1_3951 :
    Nat :=
  ec53842_1252_1_3121 ec53842_1252_1_821

@[reducible] noncomputable def ec53842_1252_1_3954 :
    Nat :=
  ec53842_1252_1_3115 ec53842_1252_1_810

@[reducible] noncomputable def ec53842_1252_1_3991 :
    Nat :=
  ec53842_1252_1_311 ec53842_1252_1_3640

@[reducible] noncomputable def ec53842_1252_1_3993 :
    Nat :=
  Nat.mul (nat_lit 1) ec53842_1252_1_3951

@[reducible] noncomputable def ec53842_1252_1_4011 :
    Nat :=
  Nat.add ec53842_1252_1_2395 ec53842_1252_1_2186

@[reducible] noncomputable def ec53842_1252_1_4021 :
    Nat :=
  ec53842_1252_1_2740 ec53842_1252_1_1961

@[reducible] noncomputable def ec53842_1252_1_4085 :
    Nat :=
  Nat.mul (nat_lit 8) ec53842_1252_1_3936

@[reducible] noncomputable def ec53842_1252_1_4097 :
    Nat :=
  Nat.mul (nat_lit 12) ec53842_1252_1_3954

@[reducible] noncomputable def ec53842_1252_1_4121 :
    Nat :=
  Nat.add ec53842_1252_1_2140 ec53842_1252_1_2503

@[reducible] noncomputable def ec53842_1252_1_4126 :
    Nat :=
  Nat.mul (nat_lit 8) ec53842_1252_1_3860

@[reducible] noncomputable def ec53842_1252_1_4127 :
    Nat :=
  Nat.add ec53842_1252_1_1860 ec53842_1252_1_2635

@[reducible] noncomputable def ec53842_1252_1_4161 :
    Nat :=
  ec53842_1252_1_311 ec53842_1252_1_3924

@[reducible] noncomputable def ec53842_1252_1_4185 :
    Nat :=
  ec53842_1252_1_2740 ec53842_1252_1_2203

@[reducible] noncomputable def ec53842_1252_1_4187 :
    Nat :=
  Nat.add ec53842_1252_1_2803 ec53842_1252_1_2012

@[reducible] noncomputable def ec53842_1252_1_4209 :
    Nat :=
  ec53842_1252_1_3122 ec53842_1252_1_1486

@[reducible] noncomputable def ec53842_1252_1_4224 :
    Nat :=
  Nat.add ec53842_1252_1_2367 ec53842_1252_1_2521

@[reducible] noncomputable def ec53842_1252_1_4241 :
    Nat :=
  Nat.add ec53842_1252_1_2926 ec53842_1252_1_1732

@[reducible] noncomputable def ec53842_1252_1_4242 :
    Nat :=
  ec53842_1252_1_3108 ec53842_1252_1_1656

@[reducible] noncomputable def ec53842_1252_1_4249 :
    Nat :=
  Nat.add ec53842_1252_1_3221 ec53842_1252_1_1146

@[reducible] noncomputable def ec53842_1252_1_4253 :
    Nat :=
  Nat.add ec53842_1252_1_2719 ec53842_1252_1_2197

@[reducible] noncomputable def ec53842_1252_1_4254 :
    Nat :=
  Nat.add ec53842_1252_1_2789 ec53842_1252_1_2012

@[reducible] noncomputable def ec53842_1252_1_4255 :
    Nat :=
  Nat.add ec53842_1252_1_3267 ec53842_1252_1_1146

@[reducible] noncomputable def ec53842_1252_1_4258 :
    Nat :=
  Nat.add ec53842_1252_1_2438 ec53842_1252_1_2420

@[reducible] noncomputable def ec53842_1252_1_4278 :
    Nat :=
  Nat.add ec53842_1252_1_2216 ec53842_1252_1_2638

@[reducible] noncomputable def ec53842_1252_1_4284 :
    Nat :=
  ec53842_1252_1_3981 ec53842_1252_1_319

@[reducible] noncomputable def ec53842_1252_1_4296 :
    Nat :=
  Nat.mul (nat_lit 8) ec53842_1252_1_4140

@[reducible] noncomputable def ec53842_1252_1_4312 :
    Nat :=
  ec53842_1252_1_3144 ec53842_1252_1_1608

@[reducible] noncomputable def ec53842_1252_1_4315 :
    Nat :=
  Nat.add ec53842_1252_1_3065 ec53842_1252_1_1732

@[reducible] noncomputable def ec53842_1252_1_4327 :
    Nat → Nat :=
  Nat.add ec53842_1252_1_4249

@[reducible] noncomputable def ec53842_1252_1_4331 :
    Nat → Nat :=
  Nat.add ec53842_1252_1_4241

@[reducible] noncomputable def ec53842_1252_1_4338 :
    Nat :=
  ec53842_1252_1_26 ec53842_1252_1_4011

@[reducible] noncomputable def ec53842_1252_1_4366 :
    Nat :=
  Nat.add ec53842_1252_1_2654 ec53842_1252_1_2501

@[reducible] noncomputable def ec53842_1252_1_4417 :
    Nat :=
  Nat.mul (nat_lit 2) ec53842_1252_1_4284

@[reducible] noncomputable def ec53842_1252_1_4435 :
    Nat :=
  Nat.add ec53842_1252_1_3085 ec53842_1252_1_2012

@[reducible] noncomputable def ec53842_1252_1_4442 :
    Nat :=
  ec53842_1252_1_3121 ec53842_1252_1_1870

@[reducible] noncomputable def ec53842_1252_1_4459 :
    Nat :=
  Nat.add ec53842_1252_1_3464 ec53842_1252_1_1146

@[reducible] noncomputable def ec53842_1252_1_4473 :
    Nat :=
  ec53842_1252_1_3379 ec53842_1252_1_1717

@[reducible] noncomputable def ec53842_1252_1_4500 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 1599)) ec53842_1252_1_4253

@[reducible] noncomputable def ec53842_1252_1_4536 :
    Nat :=
  Nat.add ec53842_1252_1_2173 ec53842_1252_1_2962

@[reducible] noncomputable def ec53842_1252_1_4539 :
    Nat :=
  Nat.add ec53842_1252_1_2159 ec53842_1252_1_2948

@[reducible] noncomputable def ec53842_1252_1_4541 :
    Nat :=
  ec53842_1252_1_2909 ec53842_1252_1_2406

@[reducible] noncomputable def ec53842_1252_1_4543 :
    Nat :=
  Nat.add ec53842_1252_1_2534 ec53842_1252_1_2757

@[reducible] noncomputable def ec53842_1252_1_4566 :
    Nat :=
  Nat.add ec53842_1252_1_2864 ec53842_1252_1_2532

@[reducible] noncomputable def ec53842_1252_1_4582 :
    Nat :=
  Nat.add ec53842_1252_1_2044 ec53842_1252_1_3177

@[reducible] noncomputable def ec53842_1252_1_4589 :
    Nat :=
  Nat.add ec53842_1252_1_2129 ec53842_1252_1_3067

@[reducible] noncomputable def ec53842_1252_1_4601 :
    Nat :=
  Nat.add ec53842_1252_1_3004 ec53842_1252_1_2242

@[reducible] noncomputable def ec53842_1252_1_4610 :
    Nat :=
  Nat.add ec53842_1252_1_2239 ec53842_1252_1_3089

@[reducible] noncomputable def ec53842_1252_1_4618 :
    Nat :=
  ec53842_1252_1_3379 ec53842_1252_1_2067

@[reducible] noncomputable def ec53842_1252_1_4627 :
    Nat :=
  Nat.add ec53842_1252_1_2394 ec53842_1252_1_2839

@[reducible] noncomputable def ec53842_1252_1_4664 :
    Nat :=
  Nat.add ec53842_1252_1_2335 ec53842_1252_1_2939

@[reducible] noncomputable def ec53842_1252_1_4712 :
    Nat :=
  Nat.add ec53842_1252_1_2762 ec53842_1252_1_2585

@[reducible] noncomputable def ec53842_1252_1_4723 :
    Nat :=
  Nat.mul (nat_lit 9) ec53842_1252_1_4618

@[reducible] noncomputable def ec53842_1252_1_4759 :
    Nat :=
  Nat.add ec53842_1252_1_2889 ec53842_1252_1_2718

@[reducible] noncomputable def ec53842_1252_1_4767 :
    Nat :=
  Nat.add ec53842_1252_1_2880 ec53842_1252_1_2637

@[reducible] noncomputable def ec53842_1252_1_4841 :
    Nat :=
  Nat.add ec53842_1252_1_2574 ec53842_1252_1_2872

@[reducible] noncomputable def ec53842_1252_1_4859 :
    Nat → Nat :=
  Nat.add ec53842_1252_1_4759

@[reducible] noncomputable def ec53842_1252_1_4860 :
    Nat :=
  ec53842_1252_1_282 ec53842_1252_1_4627

@[reducible] noncomputable def ec53842_1252_1_4908 :
    Nat :=
  Nat.add ec53842_1252_1_2885 ec53842_1252_1_2896

@[reducible] noncomputable def ec53842_1252_1_4941 :
    Nat :=
  ec53842_1252_1_3981 ec53842_1252_1_1760

@[reducible] noncomputable def ec53842_1252_1_4981 :
    Nat :=
  ec53842_1252_1_2909 ec53842_1252_1_2872

@[reducible] noncomputable def ec53842_1252_1_5017 :
    Nat :=
  Nat.add ec53842_1252_1_2988 ec53842_1252_1_2718

@[reducible] noncomputable def ec53842_1252_1_5029 :
    Nat :=
  ec53842_1252_1_248 ec53842_1252_1_4712

@[reducible] noncomputable def ec53842_1252_1_5035 :
    Nat :=
  ec53842_1252_1_26 ec53842_1252_1_4841

@[reducible] noncomputable def ec53842_1252_1_5053 :
    Nat :=
  Nat.add ec53842_1252_1_2866 ec53842_1252_1_3053

@[reducible] noncomputable def ec53842_1252_1_5070 :
    Nat :=
  Nat.add ec53842_1252_1_3223 ec53842_1252_1_2575

@[reducible] noncomputable def ec53842_1252_1_5082 :
    Nat :=
  Nat.add ec53842_1252_1_2604 ec53842_1252_1_3217

@[reducible] noncomputable def ec53842_1252_1_5127 :
    Nat :=
  Nat.add ec53842_1252_1_3307 ec53842_1252_1_2614

@[reducible] noncomputable def ec53842_1252_1_5166 :
    Nat :=
  Nat.add ec53842_1252_1_3607 ec53842_1252_1_2303

@[reducible] noncomputable def ec53842_1252_1_5208 :
    Nat :=
  Nat.add ec53842_1252_1_3842 ec53842_1252_1_2192

@[reducible] noncomputable def ec53842_1252_1_5246 :
    Nat :=
  ec53842_1252_1_1816 ec53842_1252_1_4254

@[reducible] noncomputable def ec53842_1252_1_5247 :
    Nat :=
  Nat.add ec53842_1252_1_2060 ec53842_1252_1_4121

@[reducible] noncomputable def ec53842_1252_1_5263 :
    Nat :=
  Nat.add ec53842_1252_1_2760 ec53842_1252_1_3251

@[reducible] noncomputable def ec53842_1252_1_5292 :
    Nat :=
  ec53842_1252_1_1816 ec53842_1252_1_4315

@[reducible] noncomputable def ec53842_1252_1_5302 :
    Nat :=
  Nat.add ec53842_1252_1_2943 ec53842_1252_1_2938

@[reducible] noncomputable def ec53842_1252_1_5314 :
    Nat :=
  Nat.add ec53842_1252_1_3256 ec53842_1252_1_2879

@[reducible] noncomputable def ec53842_1252_1_5319 :
    Nat :=
  ec53842_1252_1_311 ec53842_1252_1_5166

@[reducible] noncomputable def ec53842_1252_1_5324 :
    Nat :=
  ec53842_1252_1_104 ec53842_1252_1_5053

@[reducible] noncomputable def ec53842_1252_1_5329 :
    Nat :=
  ec53842_1252_1_248 ec53842_1252_1_5070

@[reducible] noncomputable def ec53842_1252_1_5338 :
    Nat :=
  Nat.add ec53842_1252_1_1968 ec53842_1252_1_4224

@[reducible] noncomputable def ec53842_1252_1_5350 :
    Nat :=
  ec53842_1252_1_2107 ec53842_1252_1_4255

@[reducible] noncomputable def ec53842_1252_1_5356 :
    Nat :=
  Nat.add ec53842_1252_1_3249 ec53842_1252_1_3084

@[reducible] noncomputable def ec53842_1252_1_5382 :
    Nat :=
  ec53842_1252_1_2107 ec53842_1252_1_4187

@[reducible] noncomputable def ec53842_1252_1_5385 :
    Nat :=
  Nat.add ec53842_1252_1_4255 ec53842_1252_1_1932

@[reducible] noncomputable def ec53842_1252_1_5412 :
    Nat :=
  Nat.add ec53842_1252_1_4187 ec53842_1252_1_1932

@[reducible] noncomputable def ec53842_1252_1_5429 :
    Nat :=
  Nat.add ec53842_1252_1_2446 ec53842_1252_1_3806

@[reducible] noncomputable def ec53842_1252_1_5431 :
    Nat :=
  Nat.add ec53842_1252_1_2982 ec53842_1252_1_3287

@[reducible] noncomputable def ec53842_1252_1_5441 :
    Nat :=
  Nat.add ec53842_1252_1_4258 ec53842_1252_1_2033

@[reducible] noncomputable def ec53842_1252_1_5468 :
    Nat :=
  ec53842_1252_1_1 ec53842_1252_1_5302

@[reducible] noncomputable def ec53842_1252_1_5473 :
    Nat :=
  ec53842_1252_1_1 ec53842_1252_1_5263

@[reducible] noncomputable def ec53842_1252_1_5474 :
    Nat :=
  ec53842_1252_1_104 ec53842_1252_1_5314

@[reducible] noncomputable def ec53842_1252_1_5479 :
    Nat :=
  Nat.add ec53842_1252_1_3186 ec53842_1252_1_3284

@[reducible] noncomputable def ec53842_1252_1_5485 :
    Nat :=
  ec53842_1252_1_4327 ec53842_1252_1_2157

@[reducible] noncomputable def ec53842_1252_1_5507 :
    Nat :=
  Nat.add ec53842_1252_1_3991 ec53842_1252_1_2562

@[reducible] noncomputable def ec53842_1252_1_5509 :
    Nat :=
  Nat.add ec53842_1252_1_3094 ec53842_1252_1_3402

@[reducible] noncomputable def ec53842_1252_1_5513 :
    Nat :=
  ec53842_1252_1_2350 ec53842_1252_1_4249

@[reducible] noncomputable def ec53842_1252_1_5517 :
    Nat :=
  ec53842_1252_1_2107 ec53842_1252_1_4435

@[reducible] noncomputable def ec53842_1252_1_5518 :
    Nat :=
  ec53842_1252_1_2350 ec53842_1252_1_4241

@[reducible] noncomputable def ec53842_1252_1_5540 :
    Nat :=
  Nat.add ec53842_1252_1_3386 ec53842_1252_1_3053

@[reducible] noncomputable def ec53842_1252_1_5561 :
    Nat :=
  ec53842_1252_1_4331 ec53842_1252_1_2157

@[reducible] noncomputable def ec53842_1252_1_5571 :
    Nat :=
  Nat.add ec53842_1252_1_3219 ec53842_1252_1_3332

@[reducible] noncomputable def ec53842_1252_1_5599 :
    Nat :=
  ec53842_1252_1_53 ec53842_1252_1_5441

@[reducible] noncomputable def ec53842_1252_1_5604 :
    Nat :=
  ec53842_1252_1_311 ec53842_1252_1_5338

@[reducible] noncomputable def ec53842_1252_1_5622 :
    Nat :=
  ec53842_1252_1_311 ec53842_1252_1_5429

@[reducible] noncomputable def ec53842_1252_1_5635 :
    Nat :=
  ec53842_1252_1_3589 ec53842_1252_1_3237

@[reducible] noncomputable def ec53842_1252_1_5733 :
    Nat :=
  ec53842_1252_1_2350 ec53842_1252_1_4459

@[reducible] noncomputable def ec53842_1252_1_5754 :
    Nat :=
  ec53842_1252_1_104 ec53842_1252_1_5540

@[reducible] noncomputable def ec53842_1252_1_5765 :
    Nat :=
  ec53842_1252_1_287 ec53842_1252_1_5479

@[reducible] noncomputable def ec53842_1252_1_5820 :
    Nat :=
  ec53842_1252_1_3968 ec53842_1252_1_3070

@[reducible] noncomputable def ec53842_1252_1_5965 :
    Nat :=
  Nat.add ec53842_1252_1_2969 ec53842_1252_1_4021

@[reducible] noncomputable def ec53842_1252_1_5971 :
    Nat :=
  Nat.add ec53842_1252_1_2731 ec53842_1252_1_4338

@[reducible] noncomputable def ec53842_1252_1_6042 :
    Nat :=
  ec53842_1252_1_4507 ec53842_1252_1_2833

@[reducible] noncomputable def ec53842_1252_1_6070 :
    Nat :=
  Nat.add ec53842_1252_1_2743 ec53842_1252_1_4500

@[reducible] noncomputable def ec53842_1252_1_6094 :
    Nat :=
  Nat.mul (nat_lit 3) ec53842_1252_1_5995

@[reducible] noncomputable def ec53842_1252_1_6124 :
    Nat :=
  Nat.add ec53842_1252_1_3927 ec53842_1252_1_3448

@[reducible] noncomputable def ec53842_1252_1_6149 :
    Nat :=
  Nat.add ec53842_1252_1_2724 ec53842_1252_1_4566

@[reducible] noncomputable def ec53842_1252_1_6192 :
    Nat :=
  Nat.add ec53842_1252_1_2522 ec53842_1252_1_4981

@[reducible] noncomputable def ec53842_1252_1_6198 :
    Nat :=
  Nat.add ec53842_1252_1_2791 ec53842_1252_1_4536

@[reducible] noncomputable def ec53842_1252_1_6205 :
    Nat :=
  ec53842_1252_1_1816 ec53842_1252_1_5382

@[reducible] noncomputable def ec53842_1252_1_6206 :
    Nat :=
  ec53842_1252_1_4162 ec53842_1252_1_3524

@[reducible] noncomputable def ec53842_1252_1_6211 :
    Nat :=
  Nat.mul (nat_lit 2) ec53842_1252_1_6055

@[reducible] noncomputable def ec53842_1252_1_6256 :
    Nat :=
  ec53842_1252_1_5194 ec53842_1252_1_2187

@[reducible] noncomputable def ec53842_1252_1_6261 :
    Nat :=
  Nat.add ec53842_1252_1_3269 ec53842_1252_1_4185

@[reducible] noncomputable def ec53842_1252_1_6270 :
    Nat :=
  Nat.add ec53842_1252_1_2998 ec53842_1252_1_4366

@[reducible] noncomputable def ec53842_1252_1_6271 :
    Nat :=
  ec53842_1252_1_2107 ec53842_1252_1_5246

@[reducible] noncomputable def ec53842_1252_1_6275 :
    Nat :=
  ec53842_1252_1_5774 ec53842_1252_1_641

@[reducible] noncomputable def ec53842_1252_1_6330 :
    Nat :=
  ec53842_1252_1_2350 ec53842_1252_1_5292

@[reducible] noncomputable def ec53842_1252_1_6350 :
    Nat :=
  Nat.add ec53842_1252_1_3054 ec53842_1252_1_4541

@[reducible] noncomputable def ec53842_1252_1_6360 :
    Nat :=
  Nat.mul (nat_lit 4) ec53842_1252_1_6242

@[reducible] noncomputable def ec53842_1252_1_6377 :
    Nat :=
  ec53842_1252_1_1816 ec53842_1252_1_5518

@[reducible] noncomputable def ec53842_1252_1_6453 :
    Nat :=
  ec53842_1252_1_2107 ec53842_1252_1_5513

@[reducible] noncomputable def ec53842_1252_1_6471 :
    Nat :=
  ec53842_1252_1_2350 ec53842_1252_1_5350

@[reducible] noncomputable def ec53842_1252_1_6512 :
    Nat :=
  Nat.add ec53842_1252_1_2266 ec53842_1252_1_5431

@[reducible] noncomputable def ec53842_1252_1_6513 :
    Nat :=
  ec53842_1252_1_4517 ec53842_1252_1_3394

@[reducible] noncomputable def ec53842_1252_1_6553 :
    Nat :=
  Nat.add ec53842_1252_1_2649 ec53842_1252_1_5208

@[reducible] noncomputable def ec53842_1252_1_6593 :
    Nat :=
  ec53842_1252_1_2107 ec53842_1252_1_5733

@[reducible] noncomputable def ec53842_1252_1_6654 :
    Nat :=
  Nat.add ec53842_1252_1_3594 ec53842_1252_1_4664

@[reducible] noncomputable def ec53842_1252_1_6710 :
    Nat :=
  ec53842_1252_1_2971 ec53842_1252_1_5178

@[reducible] noncomputable def ec53842_1252_1_6721 :
    Nat :=
  Nat.add ec53842_1252_1_2980 ec53842_1252_1_5127

@[reducible] noncomputable def ec53842_1252_1_6730 :
    Nat :=
  Nat.add ec53842_1252_1_5082 ec53842_1252_1_3015

@[reducible] noncomputable def ec53842_1252_1_6809 :
    Nat :=
  Nat.add ec53842_1252_1_2564 ec53842_1252_1_5604

@[reducible] noncomputable def ec53842_1252_1_6832 :
    Nat :=
  ec53842_1252_1_2971 ec53842_1252_1_5329

@[reducible] noncomputable def ec53842_1252_1_6934 :
    Nat :=
  ec53842_1252_1_4692 ec53842_1252_1_4108

@[reducible] noncomputable def ec53842_1252_1_6952 :
    Nat :=
  ec53842_1252_1_3042 ec53842_1252_1_5474

@[reducible] noncomputable def ec53842_1252_1_6974 :
    Nat :=
  ec53842_1252_1_4689 ec53842_1252_1_4075

@[reducible] noncomputable def ec53842_1252_1_7061 :
    Nat :=
  Nat.add ec53842_1252_1_3381 ec53842_1252_1_5247

@[reducible] noncomputable def ec53842_1252_1_7162 :
    Nat :=
  Nat.add ec53842_1252_1_2912 ec53842_1252_1_5765

@[reducible] noncomputable def ec53842_1252_1_7274 :
    Nat :=
  Nat.add ec53842_1252_1_3771 ec53842_1252_1_5319

@[reducible] noncomputable def ec53842_1252_1_7608 :
    Nat :=
  Nat.add ec53842_1252_1_4127 ec53842_1252_1_5599

@[reducible] noncomputable def ec53842_1252_1_7651 :
    Nat :=
  Nat.add ec53842_1252_1_4161 ec53842_1252_1_5622

@[reducible] noncomputable def ec53842_1252_1_7803 :
    Nat :=
  Nat.add ec53842_1252_1_3153 ec53842_1252_1_6512

@[reducible] noncomputable def ec53842_1252_1_7874 :
    Nat :=
  Nat.add ec53842_1252_1_4767 ec53842_1252_1_5468

@[reducible] noncomputable def ec53842_1252_1_7880 :
    Nat :=
  Nat.add ec53842_1252_1_5017 ec53842_1252_1_5324

@[reducible] noncomputable def ec53842_1252_1_8031 :
    Nat :=
  ec53842_1252_1_4859 ec53842_1252_1_5754

@[reducible] noncomputable def ec53842_1252_1_8177 :
    Nat :=
  Nat.add ec53842_1252_1_4543 ec53842_1252_1_6149

@[reducible] noncomputable def ec53842_1252_1_8192 :
    Nat :=
  Nat.add ec53842_1252_1_6192 ec53842_1252_1_4601

@[reducible] noncomputable def ec53842_1252_1_8465 :
    Nat :=
  Nat.add ec53842_1252_1_5356 ec53842_1252_1_6124

@[reducible] noncomputable def ec53842_1252_1_8557 :
    Nat :=
  Nat.add ec53842_1252_1_4860 ec53842_1252_1_6730

@[reducible] noncomputable def ec53842_1252_1_8584 :
    Nat :=
  Nat.add ec53842_1252_1_6261 ec53842_1252_1_5509

@[reducible] noncomputable def ec53842_1252_1_8628 :
    Nat :=
  ec53842_1252_1_4859 ec53842_1252_1_6952

@[reducible] noncomputable def ec53842_1252_1_8637 :
    Nat :=
  Nat.add ec53842_1252_1_2908 ec53842_1252_1_7874

@[reducible] noncomputable def ec53842_1252_1_8646 :
    Nat :=
  ec53842_1252_1_3042 ec53842_1252_1_7880

@[reducible] noncomputable def ec53842_1252_1_8726 :
    Nat :=
  Nat.add ec53842_1252_1_5329 ec53842_1252_1_6710

@[reducible] noncomputable def ec53842_1252_1_8781 :
    Nat :=
  ec53842_1252_1_3042 ec53842_1252_1_8031

@[reducible] noncomputable def ec53842_1252_1_8859 :
    Nat :=
  Nat.add ec53842_1252_1_5029 ec53842_1252_1_7162

@[reducible] noncomputable def ec53842_1252_1_8902 :
    Nat :=
  Nat.add ec53842_1252_1_5605 ec53842_1252_1_6832

@[reducible] noncomputable def ec53842_1252_1_8956 :
    Nat :=
  Nat.add ec53842_1252_1_6721 ec53842_1252_1_5971

@[reducible] noncomputable def ec53842_1252_1_9088 :
    Nat :=
  Nat.add ec53842_1252_1_2945 ec53842_1252_1_8465

@[reducible] noncomputable def ec53842_1252_1_9131 :
    Nat :=
  Nat.add ec53842_1252_1_5035 ec53842_1252_1_7803

@[reducible] noncomputable def ec53842_1252_1_9631 :
    Nat :=
  Nat.add ec53842_1252_1_6350 ec53842_1252_1_8192

@[reducible] noncomputable def ec53842_1252_1_9747 :
    Nat :=
  Nat.add ec53842_1252_1_5965 ec53842_1252_1_8584

@[reducible] noncomputable def ec53842_1252_1_9790 :
    Nat :=
  Nat.add ec53842_1252_1_6270 ec53842_1252_1_8557

end Engine

end OAI.NumberTheory.Transcendence.LoopD
end


