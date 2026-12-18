-- Prove2me | Definitions.hex_cb.hex_8e.Def_OAIQ847CP037
-- name    : OAIQ847CP037
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-17T22:33:57.489482+00:00
-- url     : https://prove2.me/theorems/cb8e5416-76de-59a5-8170-bad073ff72fa
-- title:
--   Definitions bundle OAIQ847CP037 of the split of OpenAI, Curve-period approximation and subspace results (openai/math family 382, Lean-only)
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.Transcendence.CurvePeriods.irrationality_exponent`, `OAI.NumberTheory.Transcendence.CurvePeriods.polynomial_approximation`, `OAI.NumberTheory.Transcendence.CurvePeriods.simultaneous_approximation`, `OAI.NumberTheory.Transcendence.CurvePeriods.projective_subspace`, `OAI.NumberTheory.Transcendence.CurvePeriods.integer_subspace`, `OAI.NumberTheory.Transcendence.CurvePeriods.PiApproximation.polynomial_approximation` and `OAI.NumberTheory.Transcendence.CurvePeriods.PiApproximation.simultaneous_approximation`, carved from OpenAI's openai/math development (OpenAI, *Curve-period approximation and subspace results (openai/math family 382, Lean-only)*, OpenAI Math Release, December 12, 2026, result family 382, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 1060 declarations of OpenAI's Lean: 1060 definitions. The definitions and types are `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_13139`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_13140`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_13142`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_13146`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_13152`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_13153`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_13159`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_13162`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_13169`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_13171`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_13173`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_13176`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_13177`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_13178`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_13180`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_13183`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_13185`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_13186`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_13193`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_13194`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_13198`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_13199`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_13200`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_13201`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_13205`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_13207`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_13208`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_13216`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_13225`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_13228`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_13229`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_13234`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_13236`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_13237`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_13238`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_13239`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_13240`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_13241`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_13243`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_13247` and 1020 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`Transcendence_MixedTate_LoopD_Scales`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/MixedTate/LoopD/Scales.lean).
--
--   **Imports.** It imports the bundles `OAIQ847CP033` and `OAIQ847CP034` of this split.
--
--   **Imported by** (directly, in this split): the bundle `OAIQ847CP040`.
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
import Definitions.hex_24.hex_5c.Def_OAIQ847CP033
import Definitions.hex_ec.hex_37.Def_OAIQ847CP034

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

@[reducible] noncomputable def ec53842_1252_1_752 :
    Nat :=
  ec53842_1252_1_603 (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_1348 :
    Nat → Nat :=
  Nat.add ec53842_1252_1_1124

@[reducible] noncomputable def ec53842_1252_1_1362 :
    Nat :=
  ec53842_1252_1_934 ec53842_1252_1_91

@[reducible] noncomputable def ec53842_1252_1_1369 :
    Nat :=
  Nat.mul (nat_lit 33741) ec53842_1252_1_1093

@[reducible] noncomputable def ec53842_1252_1_1386 :
    Nat :=
  Nat.mul (nat_lit 100) ec53842_1252_1_1155

@[reducible] noncomputable def ec53842_1252_1_1405 :
    Nat :=
  Nat.mul (nat_lit 270222923157004615680) ec53842_1252_1_1251

@[reducible] noncomputable def ec53842_1252_1_1437 :
    Nat :=
  Nat.mul (nat_lit 5) ec53842_1252_1_1283

@[reducible] noncomputable def ec53842_1252_1_1450 :
    Nat :=
  Nat.mul (nat_lit 100) ec53842_1252_1_1226

@[reducible] noncomputable def ec53842_1252_1_1461 :
    Nat :=
  ec53842_1252_1_919 ec53842_1252_1_149

@[reducible] noncomputable def ec53842_1252_1_1470 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec53842_1252_1_1184

@[reducible] noncomputable def ec53842_1252_1_1481 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec53842_1252_1_1137

@[reducible] noncomputable def ec53842_1252_1_1485 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec53842_1252_1_1200

@[reducible] noncomputable def ec53842_1252_1_1507 :
    Nat :=
  ec53842_1252_1_977 ec53842_1252_1_113

@[reducible] noncomputable def ec53842_1252_1_1510 :
    Nat :=
  Nat.add (nat_lit 0) ec53842_1252_1_1200

@[reducible] noncomputable def ec53842_1252_1_1513 :
    Nat :=
  Nat.mul (nat_lit 2097152) ec53842_1252_1_1263

@[reducible] noncomputable def ec53842_1252_1_1523 :
    Nat :=
  ec53842_1252_1_975 ec53842_1252_1_276

@[reducible] noncomputable def ec53842_1252_1_1543 :
    Nat :=
  ec53842_1252_1_916 ec53842_1252_1_59

@[reducible] noncomputable def ec53842_1252_1_1563 :
    Nat :=
  ec53842_1252_1_880 ec53842_1252_1_209

@[reducible] noncomputable def ec53842_1252_1_1573 :
    Nat :=
  ec53842_1252_1_974 ec53842_1252_1_265

@[reducible] noncomputable def ec53842_1252_1_1586 :
    Nat :=
  Nat.add (nat_lit 0) ec53842_1252_1_1205

@[reducible] noncomputable def ec53842_1252_1_1595 :
    Nat :=
  ec53842_1252_1_1312 (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_1602 :
    Nat :=
  ec53842_1252_1_1316 (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_1605 :
    Nat :=
  ec53842_1252_1_968 ec53842_1252_1_103

@[reducible] noncomputable def ec53842_1252_1_1636 :
    Nat :=
  Nat.mul (nat_lit 1450710983537555008389119993) ec53842_1252_1_1067

@[reducible] noncomputable def ec53842_1252_1_1660 :
    Nat :=
  Nat.mul (nat_lit 137437904896) ec53842_1252_1_1194

@[reducible] noncomputable def ec53842_1252_1_1688 :
    Nat :=
  ec53842_1252_1_878 ec53842_1252_1_52

@[reducible] noncomputable def ec53842_1252_1_1702 :
    Nat :=
  Nat.mul (nat_lit 1048577) ec53842_1252_1_1205

@[reducible] noncomputable def ec53842_1252_1_1703 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec53842_1252_1_1176

@[reducible] noncomputable def ec53842_1252_1_1719 :
    Nat :=
  Nat.mul (nat_lit 46680734274277143162650624) ec53842_1252_1_1216

@[reducible] noncomputable def ec53842_1252_1_1728 :
    Nat :=
  ec53842_1252_1_913 ec53842_1252_1_211

@[reducible] noncomputable def ec53842_1252_1_1733 :
    Nat :=
  ec53842_1252_1_869 ec53842_1252_1_95

@[reducible] noncomputable def ec53842_1252_1_1740 :
    Nat :=
  Nat.mul (nat_lit 593576231311507456) ec53842_1252_1_1206

@[reducible] noncomputable def ec53842_1252_1_1755 :
    Nat :=
  Nat.mul (nat_lit 1048577) ec53842_1252_1_1200

@[reducible] noncomputable def ec53842_1252_1_1766 :
    Nat :=
  ec53842_1252_1_857 ec53842_1252_1_108

@[reducible] noncomputable def ec53842_1252_1_1767 :
    Nat :=
  ec53842_1252_1_911 ec53842_1252_1_8

@[reducible] noncomputable def ec53842_1252_1_1781 :
    Nat :=
  ec53842_1252_1_875 ec53842_1252_1_3

@[reducible] noncomputable def ec53842_1252_1_1784 :
    Nat :=
  ec53842_1252_1_932 ec53842_1252_1_103

@[reducible] noncomputable def ec53842_1252_1_1789 :
    Nat :=
  Nat.mul (nat_lit 251658240) ec53842_1252_1_1241

@[reducible] noncomputable def ec53842_1252_1_1791 :
    Nat :=
  ec53842_1252_1_922 ec53842_1252_1_82

@[reducible] noncomputable def ec53842_1252_1_1794 :
    Nat :=
  Nat.mul (nat_lit 5) ec53842_1252_1_1028

@[reducible] noncomputable def ec53842_1252_1_1798 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 37)) ec53842_1252_1_1183

@[reducible] noncomputable def ec53842_1252_1_1800 :
    Nat :=
  ec53842_1252_1_248 ec53842_1252_1_1124

@[reducible] noncomputable def ec53842_1252_1_1804 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 12089258196146291736575992)) ec53842_1252_1_1223

@[reducible] noncomputable def ec53842_1252_1_1817 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 47536897508558602514894678687738)) ec53842_1252_1_1198

@[reducible] noncomputable def ec53842_1252_1_1818 :
    Nat :=
  ec53842_1252_1_222 ec53842_1252_1_1253

@[reducible] noncomputable def ec53842_1252_1_1820 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 39614081257132168762411712496)) ec53842_1252_1_1288

@[reducible] noncomputable def ec53842_1252_1_1821 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 1160598617588855897597928275965)) ec53842_1252_1_1232

@[reducible] noncomputable def ec53842_1252_1_1825 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 39614081257132168762411712506)) ec53842_1252_1_1159

@[reducible] noncomputable def ec53842_1252_1_1827 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 68)) ec53842_1252_1_1208

@[reducible] noncomputable def ec53842_1252_1_1828 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 39614081164898448393863954416)) ec53842_1252_1_1288

@[reducible] noncomputable def ec53842_1252_1_1839 :
    Nat :=
  ec53842_1252_1_913 ec53842_1252_1_399

@[reducible] noncomputable def ec53842_1252_1_1855 :
    Nat :=
  ec53842_1252_1_922 ec53842_1252_1_498

@[reducible] noncomputable def ec53842_1252_1_1859 :
    Nat :=
  ec53842_1252_1_991 ec53842_1252_1_551

@[reducible] noncomputable def ec53842_1252_1_1861 :
    Nat :=
  ec53842_1252_1_934 ec53842_1252_1_377

@[reducible] noncomputable def ec53842_1252_1_1880 :
    Nat :=
  Nat.mul (nat_lit 100) ec53842_1252_1_1362

@[reducible] noncomputable def ec53842_1252_1_1884 :
    Nat :=
  ec53842_1252_1_932 ec53842_1252_1_542

@[reducible] noncomputable def ec53842_1252_1_1890 :
    Nat :=
  ec53842_1252_1_1312 ec53842_1252_1_163

@[reducible] noncomputable def ec53842_1252_1_1897 :
    Nat :=
  ec53842_1252_1_915 ec53842_1252_1_348

@[reducible] noncomputable def ec53842_1252_1_1899 :
    Nat :=
  ec53842_1252_1_857 ec53842_1252_1_428

@[reducible] noncomputable def ec53842_1252_1_1904 :
    Nat :=
  Nat.mul (nat_lit 2) ec53842_1252_1_1595

@[reducible] noncomputable def ec53842_1252_1_1914 :
    Nat :=
  ec53842_1252_1_968 ec53842_1252_1_542

@[reducible] noncomputable def ec53842_1252_1_1925 :
    Nat :=
  ec53842_1252_1_869 ec53842_1252_1_487

@[reducible] noncomputable def ec53842_1252_1_1928 :
    Nat :=
  Nat.mul (nat_lit 65536) ec53842_1252_1_1784

@[reducible] noncomputable def ec53842_1252_1_1953 :
    Nat :=
  Nat.mul (nat_lit 5000) ec53842_1252_1_1461

@[reducible] noncomputable def ec53842_1252_1_1966 :
    Nat :=
  ec53842_1252_1_974 ec53842_1252_1_373

@[reducible] noncomputable def ec53842_1252_1_1975 :
    Nat :=
  ec53842_1252_1_1316 ec53842_1252_1_163

@[reducible] noncomputable def ec53842_1252_1_1977 :
    Nat :=
  ec53842_1252_1_878 ec53842_1252_1_472

@[reducible] noncomputable def ec53842_1252_1_1978 :
    Nat :=
  ec53842_1252_1_875 ec53842_1252_1_350

@[reducible] noncomputable def ec53842_1252_1_1980 :
    Nat :=
  ec53842_1252_1_880 ec53842_1252_1_453

@[reducible] noncomputable def ec53842_1252_1_2042 :
    Nat :=
  ec53842_1252_1_948 ec53842_1252_1_390

@[reducible] noncomputable def ec53842_1252_1_2045 :
    Nat :=
  ec53842_1252_1_977 ec53842_1252_1_515

@[reducible] noncomputable def ec53842_1252_1_2048 :
    Nat :=
  ec53842_1252_1_975 ec53842_1252_1_415

@[reducible] noncomputable def ec53842_1252_1_2076 :
    Nat :=
  ec53842_1252_1_911 ec53842_1252_1_552

@[reducible] noncomputable def ec53842_1252_1_2092 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec53842_1252_1_1543

@[reducible] noncomputable def ec53842_1252_1_2100 :
    Nat :=
  ec53842_1252_1_916 ec53842_1252_1_444

@[reducible] noncomputable def ec53842_1252_1_2111 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 16492673368062)) ec53842_1252_1_1586

@[reducible] noncomputable def ec53842_1252_1_2123 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 2951456533795322685554686)) ec53842_1252_1_1510

@[reducible] noncomputable def ec53842_1252_1_2130 :
    Nat :=
  Nat.mul (nat_lit 12800) ec53842_1252_1_1839

@[reducible] noncomputable def ec53842_1252_1_2176 :
    Nat :=
  Nat.mul (nat_lit 65536) ec53842_1252_1_1897

@[reducible] noncomputable def ec53842_1252_1_13139 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14458752802590964930269699481200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14458752802590964930269699481200) ec53842_1252_1_745) :=
  fun (s : Nat) ↦ ec53842_1252_1_12289 s (ec53842_1252_1_12363 s)

@[reducible] noncomputable def ec53842_1252_1_13140 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 531927360630436836409344000120) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 531927360630436836409344000120) ec53842_1252_1_257) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 531927360630436836409344000120) ec53842_1252_1_257 ec53842_1252_1_576 (ec53842_1252_1_12801 s)

@[reducible] noncomputable def ec53842_1252_1_13142 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2374304925246030024) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2374304925246030024) ec53842_1252_1_415) :=
  fun (k s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2374304925246030024) ec53842_1252_1_415 (ec53842_1252_1_11895 k) (ec53842_1252_1_12444 s)

@[reducible] noncomputable def ec53842_1252_1_13146 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec53842_1252_1_519 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec53842_1252_1_519) :=
  fun (s : Nat) ↦ ec53842_1252_1_684 (ec53842_1252_1_13028 s)

@[reducible] noncomputable def ec53842_1252_1_13152 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4718596) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4718596) ec53842_1252_1_492) :=
  fun (s : Nat) ↦ ec53842_1252_1_12333 s (ec53842_1252_1_12415 s)

@[reducible] noncomputable def ec53842_1252_1_13153 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14458752802590964930269699481200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14458752802590964930269699481200) ec53842_1252_1_745) :=
  fun (s : Nat) ↦ ec53842_1252_1_12289 s (ec53842_1252_1_12379 s)

@[reducible] noncomputable def ec53842_1252_1_13159 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 950737949639244690543631748020317560) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 950737949639244690543631748020317560) ec53842_1252_1_204) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 950737949639244690543631748020317560) ec53842_1252_1_204 ec53842_1252_1_576 (ec53842_1252_1_12778 s)

@[reducible] noncomputable def ec53842_1252_1_13162 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3600127704648171500445806374896543088) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3600127704648171500445806374896543088) ec53842_1252_1_813) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3600127704648171500445806374896543088) ec53842_1252_1_813 (ec53842_1252_1_11868 s) (ec53842_1252_1_12428 s)

@[reducible] noncomputable def ec53842_1252_1_13169 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec53842_1252_1_464) :=
  fun (s : Nat) ↦ ec53842_1252_1_841 (ec53842_1252_1_11948 s) (ec53842_1252_1_12498 s)

@[reducible] noncomputable def ec53842_1252_1_13171 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8388872) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8388872) ec53842_1252_1_493) :=
  fun (k : Nat) ↦ ec53842_1252_1_670 ec53842_1252_1_859 (ec53842_1252_1_12966 k)

@[reducible] noncomputable def ec53842_1252_1_13173 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2535301200335566221169387690360832100) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2535301200335566221169387690360832100) ec53842_1252_1_102) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2535301200335566221169387690360832100) ec53842_1252_1_102 ec53842_1252_1_576 (ec53842_1252_1_12762 s)

@[reducible] noncomputable def ec53842_1252_1_13176 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (k : Nat) ↦ ec53842_1252_1_1619 (ec53842_1252_1_13102 k)

@[reducible] noncomputable def ec53842_1252_1_13177 :
    Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 21778071482940056827133360095977692463108) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21778071482940056827133360095977692463108) ec53842_1252_1_790) :=
  fun (k d s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 21778071482940056827133360095977692463108) ec53842_1252_1_790 (ec53842_1252_1_239 s) (ec53842_1252_1_12680 k d)

@[reducible] noncomputable def ec53842_1252_1_13178 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 483570327845851669908689606400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 483570327845851669908689606400) ec53842_1252_1_22) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 483570327845851669908689606400) ec53842_1252_1_22 ec53842_1252_1_576 (ec53842_1252_1_12733 s)

@[reducible] noncomputable def ec53842_1252_1_13180 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2535301200335566221169387691409408100) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2535301200335566221169387691409408100) ec53842_1252_1_195) :=
  fun (s : Nat) ↦ ec53842_1252_1_427 (ec53842_1252_1_11878 s) (ec53842_1252_1_12661 s)

@[reducible] noncomputable def ec53842_1252_1_13183 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 580284393415022003355648484) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 580284393415022003355648484) ec53842_1252_1_66) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 580284393415022003355648484) ec53842_1252_1_66 ec53842_1252_1_576 (ec53842_1252_1_12710 s)

@[reducible] noncomputable def ec53842_1252_1_13185 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5802843934150220033556480120) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5802843934150220033556480120) ec53842_1252_1_312) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5802843934150220033556480120) ec53842_1252_1_312 ec53842_1252_1_576 (ec53842_1252_1_12746 s)

@[reducible] noncomputable def ec53842_1252_1_13186 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6247538564456075083043115016763868285252403200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6247538564456075083043115016763868285252403200) ec53842_1252_1_401) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6247538564456075083043115016763868285252403200) ec53842_1252_1_401 ec53842_1252_1_2813 (ec53842_1252_1_12704 s)

@[reducible] noncomputable def ec53842_1252_1_13193 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (s : Nat) ↦ ec53842_1252_1_1285 (ec53842_1252_1_13169 s)

@[reducible] noncomputable def ec53842_1252_1_13194 :
    (ι : Type) → Fintype ι → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 332306998941393264965510945419558916) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 332306998941393264965510945419558916) ec53842_1252_1_99) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 332306998941393264965510945419558916) ec53842_1252_1_99 (ec53842_1252_1_12840 ι ec_h0 d) ec53842_1252_1_1674

@[reducible] noncomputable def ec53842_1252_1_13198 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2901421967075110019452115606000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2901421967075110019452115606000) ec53842_1252_1_1085) :=
  fun (s : Nat) ↦ ec53842_1252_1_1751 (ec53842_1252_1_12192 s) (ec53842_1252_1_12530 s)

@[reducible] noncomputable def ec53842_1252_1_13199 :
    (ι : Type) → Fintype ι → Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40) ec53842_1252_1_409) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40) ec53842_1252_1_409 (ec53842_1252_1_11760 ι ec_h0) (ec53842_1252_1_12652 C c d)

@[reducible] noncomputable def ec53842_1252_1_13200 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) ec53842_1252_1_468) :=
  fun (d : Nat) ↦ ec53842_1252_1_852 ec53842_1252_1_859 (ec53842_1252_1_13008 d)

@[reducible] noncomputable def ec53842_1252_1_13201 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (s : Nat) ↦ ec53842_1252_1_1195 (ec53842_1252_1_13113 s)

@[reducible] noncomputable def ec53842_1252_1_13205 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (s : Nat) ↦ ec53842_1252_1_1078 (ec53842_1252_1_13152 s)

@[reducible] noncomputable def ec53842_1252_1_13207 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 136) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 136) ec53842_1252_1_245) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 136) ec53842_1252_1_245 (ec53842_1252_1_11868 s) (ec53842_1252_1_12528 s)

@[reducible] noncomputable def ec53842_1252_1_13208 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32) ec53842_1252_1_163) :=
  fun (s : Nat) ↦ ec53842_1252_1_445 (ec53842_1252_1_12219 s) (ec53842_1252_1_12534 s)

@[reducible] noncomputable def ec53842_1252_1_13216 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 87150978765690771357622953620276300) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 87150978765690771357622953620276300) ec53842_1252_1_1167) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 87150978765690771357622953620276300) ec53842_1252_1_1167 ec53842_1252_1_3009 (ec53842_1252_1_12856 s)

@[reducible] noncomputable def ec53842_1252_1_13225 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2176066475306332514589087402000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2176066475306332514589087402000) ec53842_1252_1_779) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2176066475306332514589087402000) ec53842_1252_1_779 ec53842_1252_1_3009 (ec53842_1252_1_12822 s)

@[reducible] noncomputable def ec53842_1252_1_13228 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2901421967075110019452115606000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2901421967075110019452115606000) ec53842_1252_1_1583) :=
  fun (s : Nat) ↦ ec53842_1252_1_1892 (ec53842_1252_1_12192 s) (ec53842_1252_1_12558 s)

@[reducible] noncomputable def ec53842_1252_1_13229 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 33849922949209616893608014800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 33849922949209616893608014800) ec53842_1252_1_1036) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 33849922949209616893608014800) ec53842_1252_1_1036 ec53842_1252_1_3009 (ec53842_1252_1_12863 s)

@[reducible] noncomputable def ec53842_1252_1_13234 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 71229147757380897720100) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 71229147757380897720100) ec53842_1252_1_518) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 71229147757380897720100) ec53842_1252_1_518 (ec53842_1252_1_11878 s) (ec53842_1252_1_12604 s)

@[reducible] noncomputable def ec53842_1252_1_13236 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36028522141319172) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36028522141319172) ec53842_1252_1_515) :=
  fun (k : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 36028522141319172) ec53842_1252_1_515 (ec53842_1252_1_12169 k) (ec53842_1252_1_12357 k)

@[reducible] noncomputable def ec53842_1252_1_13237 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8388872) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8388872) ec53842_1252_1_698) :=
  fun (k : Nat) ↦ ec53842_1252_1_1244 ec53842_1252_1_2752 (ec53842_1252_1_13171 k)

@[reducible] noncomputable def ec53842_1252_1_13238 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 186722937097108572655058948) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 186722937097108572655058948) ec53842_1252_1_479) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 186722937097108572655058948) ec53842_1252_1_479 (ec53842_1252_1_12175 s) (ec53842_1252_1_12420 s)

@[reducible] noncomputable def ec53842_1252_1_13239 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 158456325028528675049646850028) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 158456325028528675049646850028) ec53842_1252_1_532) :=
  fun (d : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 158456325028528675049646850028) ec53842_1252_1_532 (ec53842_1252_1_12212 d) (ec53842_1252_1_12361 d)

@[reducible] noncomputable def ec53842_1252_1_13240 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32047368) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32047368) ec53842_1252_1_139) :=
  fun (k : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 32047368) ec53842_1252_1_139 ec53842_1252_1_576 (ec53842_1252_1_12923 k)

@[reducible] noncomputable def ec53842_1252_1_13241 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec53842_1252_1_464) :=
  fun (s : Nat) ↦ ec53842_1252_1_841 (ec53842_1252_1_12322 s) (ec53842_1252_1_12542 s)

@[reducible] noncomputable def ec53842_1252_1_13243 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4835703278458516699086880) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278458516699086880) ec53842_1252_1_675) :=
  fun (k : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4835703278458516699086880) ec53842_1252_1_675 (ec53842_1252_1_12130 k) (ec53842_1252_1_12421 k)

@[reducible] noncomputable def ec53842_1252_1_13247 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 144587528025909649302696994808) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 144587528025909649302696994808) ec53842_1252_1_391) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 144587528025909649302696994808) ec53842_1252_1_391 (ec53842_1252_1_11878 s) (ec53842_1252_1_12620 s)

@[reducible] noncomputable def ec53842_1252_1_13249 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec53842_1252_1_519) :=
  fun (s : Nat) ↦ ec53842_1252_1_684 (ec53842_1252_1_12322 s) (ec53842_1252_1_12486 s)

@[reducible] noncomputable def ec53842_1252_1_13250 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20615485181679236) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20615485181679236) ec53842_1252_1_1213) :=
  fun (k s : Nat) ↦ ec53842_1252_1_1570 (ec53842_1252_1_11895 k) (ec53842_1252_1_12833 s)

@[reducible] noncomputable def ec53842_1252_1_13252 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 552812744) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 552812744) ec53842_1252_1_263) :=
  fun (k : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 552812744) ec53842_1252_1_263 ec53842_1252_1_576 (ec53842_1252_1_12985 k)

@[reducible] noncomputable def ec53842_1252_1_13253 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2374304925357441124) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2374304925357441124) ec53842_1252_1_350) :=
  fun (k : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2374304925357441124) ec53842_1252_1_350 (ec53842_1252_1_12169 k) (ec53842_1252_1_12423 k)

@[reducible] noncomputable def ec53842_1252_1_13254 :
    Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec53842_1252_1_519) :=
  fun (C c d : Nat) ↦ ec53842_1252_1_684 (ec53842_1252_1_344 c) (ec53842_1252_1_13075 C c d)

@[reducible] noncomputable def ec53842_1252_1_13255 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 158456325028528675049646850148) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 158456325028528675049646850148) ec53842_1252_1_369) :=
  fun (d : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 158456325028528675049646850148) ec53842_1252_1_369 ec53842_1252_1_2752 (ec53842_1252_1_12968 d)

@[reducible] noncomputable def ec53842_1252_1_13256 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 549756076036) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 549756076036) ec53842_1252_1_549) :=
  fun (k : Nat) ↦ ec53842_1252_1_820 (ec53842_1252_1_12169 k) (ec53842_1252_1_12649 k)

@[reducible] noncomputable def ec53842_1252_1_13260 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 11805826135181582804451328) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11805826135181582804451328) ec53842_1252_1_373) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 11805826135181582804451328) ec53842_1252_1_373 (ec53842_1252_1_12143 s) (ec53842_1252_1_12399 s)

@[reducible] noncomputable def ec53842_1252_1_13263 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1080891692628018582728) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1080891692628018582728) ec53842_1252_1_498) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1080891692628018582728) ec53842_1252_1_498 (ec53842_1252_1_11878 s) (ec53842_1252_1_12606 s)

@[reducible] noncomputable def ec53842_1252_1_13266 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  fun (s : Nat) ↦ ec53842_1252_1_225 (ec53842_1252_1_13028 s) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

@[reducible] noncomputable def ec53842_1252_1_13268 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1006633444) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1006633444) ec53842_1252_1_390) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1006633444) ec53842_1252_1_390 (ec53842_1252_1_11852 s) (ec53842_1252_1_12595 s)

@[reducible] noncomputable def ec53842_1252_1_13269 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2535301200335566221169387691409408100) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2535301200335566221169387691409408100) ec53842_1252_1_504) :=
  fun (s : Nat) ↦ ec53842_1252_1_660 ec53842_1252_1_576 (ec53842_1252_1_13180 s)

@[reducible] noncomputable def ec53842_1252_1_13270 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2748758097940004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2748758097940004) ec53842_1252_1_547) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2748758097940004) ec53842_1252_1_547 (ec53842_1252_1_12143 s) (ec53842_1252_1_12435 s)

@[reducible] noncomputable def ec53842_1252_1_13272 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5528191440) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5528191440) ec53842_1252_1_183) :=
  fun (k : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5528191440) ec53842_1252_1_183 ec53842_1252_1_576 (ec53842_1252_1_12904 k)

@[reducible] noncomputable def ec53842_1252_1_13273 :
    Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec53842_1252_1_519) :=
  fun (C c d : Nat) ↦ ec53842_1252_1_12254 C c d (ec53842_1252_1_12618 C c d)

@[reducible] noncomputable def ec53842_1252_1_13274 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7229376401295482465134849740800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7229376401295482465134849740800) ec53842_1252_1_657) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7229376401295482465134849740800) ec53842_1252_1_657 (ec53842_1252_1_12175 s) (ec53842_1252_1_12346 s)

@[reducible] noncomputable def ec53842_1252_1_13275 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1208925819614629174771724000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1208925819614629174771724000) ec53842_1252_1_746) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1208925819614629174771724000) ec53842_1252_1_746 (ec53842_1252_1_11878 s) (ec53842_1252_1_12630 s)

@[reducible] noncomputable def ec53842_1252_1_13279 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) ec53842_1252_1_769) :=
  fun (s : Nat) ↦ ec53842_1252_1_1299 (ec53842_1252_1_12322 s) (ec53842_1252_1_12554 s)

@[reducible] noncomputable def ec53842_1252_1_13283 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (s : Nat) ↦ ec53842_1252_1_1195 (ec53842_1252_1_13249 s)

@[reducible] noncomputable def ec53842_1252_1_13284 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 26596368031521841844977711600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26596368031521841844977711600) ec53842_1252_1_775) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 26596368031521841844977711600) ec53842_1252_1_775 ec53842_1252_1_2813 (ec53842_1252_1_13049 s)

@[reducible] noncomputable def ec53842_1252_1_13285 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (k : Nat) ↦ ec53842_1252_1_1092 (ec53842_1252_1_13256 k)

@[reducible] noncomputable def ec53842_1252_1_13287 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (k : Nat) ↦ ec53842_1252_1_1479 (ec53842_1252_1_13237 k)

@[reducible] noncomputable def ec53842_1252_1_13289 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83369143549551913809252967399098625141191480000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83369143549551913809252967399098625141191480000) ec53842_1252_1_727) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 83369143549551913809252967399098625141191480000) ec53842_1252_1_727 ec53842_1252_1_2813 (ec53842_1252_1_13027 s)

@[reducible] noncomputable def ec53842_1252_1_13290 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2901421967075110019452115606000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2901421967075110019452115606000) ec53842_1252_1_768) :=
  fun (s : Nat) ↦ ec53842_1252_1_1306 (ec53842_1252_1_12299 s) (ec53842_1252_1_12603 s)

@[reducible] noncomputable def ec53842_1252_1_13293 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2369494606444673182552559486000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2369494606444673182552559486000) ec53842_1252_1_1734) :=
  fun (s : Nat) ↦ ec53842_1252_1_1920 (ec53842_1252_1_12412 s) (ec53842_1252_1_12531 s)

@[reducible] noncomputable def ec53842_1252_1_13295 :
    Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (C c d : Nat) ↦ ec53842_1252_1_1195 (ec53842_1252_1_13273 C c d)

@[reducible] noncomputable def ec53842_1252_1_13299 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4835703278458516699086877600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278458516699086877600) ec53842_1252_1_719) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4835703278458516699086877600) ec53842_1252_1_719 ec53842_1252_1_2813 (ec53842_1252_1_13103 s)

@[reducible] noncomputable def ec53842_1252_1_13301 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1208925819614629174771719000800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1208925819614629174771719000800) ec53842_1252_1_632) :=
  fun (s : Nat) ↦ ec53842_1252_1_1088 (ec53842_1252_1_12215 s) (ec53842_1252_1_12730 s)

@[reducible] noncomputable def ec53842_1252_1_13314 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (s : Nat) ↦ ec53842_1252_1_1285 (ec53842_1252_1_13241 s)

@[reducible] noncomputable def ec53842_1252_1_13317 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) ec53842_1252_1_731) :=
  fun (d : Nat) ↦ ec53842_1252_1_1118 ec53842_1252_1_2752 (ec53842_1252_1_13200 d)

@[reducible] noncomputable def ec53842_1252_1_13339 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (k s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2374304925246030024) ec53842_1252_1_682 (ec53842_1252_1_13142 k s)

@[reducible] noncomputable def ec53842_1252_1_13340 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10128528054038388995581923219210440) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10128528054038388995581923219210440) ec53842_1252_1_527) :=
  fun (c s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 10128528054038388995581923219210440) ec53842_1252_1_527 ec53842_1252_1_2813 (ec53842_1252_1_13070 c s)

@[reducible] noncomputable def ec53842_1252_1_13341 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2535301200335566221169387691409408100) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2535301200335566221169387691409408100) ec53842_1252_1_810) :=
  fun (s : Nat) ↦ ec53842_1252_1_3767 (ec53842_1252_1_13269 s)

@[reducible] noncomputable def ec53842_1252_1_13343 :
    Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (C c d : Nat) ↦ ec53842_1252_1_1195 (ec53842_1252_1_13254 C c d)

@[reducible] noncomputable def ec53842_1252_1_13346 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 126752383275035493939602143762186440) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 126752383275035493939602143762186440) ec53842_1252_1_528) :=
  fun (c s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 126752383275035493939602143762186440) ec53842_1252_1_528 ec53842_1252_1_2813 (ec53842_1252_1_13076 c s)

@[reducible] noncomputable def ec53842_1252_1_13355 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2535301200335566221169387690360832100) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2535301200335566221169387690360832100) ec53842_1252_1_521) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2535301200335566221169387690360832100) ec53842_1252_1_521 ec53842_1252_1_2813 (ec53842_1252_1_13173 s)

@[reducible] noncomputable def ec53842_1252_1_13357 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3600127704648171500445806374896543088) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3600127704648171500445806374896543088) ec53842_1252_1_1295) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3600127704648171500445806374896543088) ec53842_1252_1_1295 ec53842_1252_1_2813 (ec53842_1252_1_13162 s)

@[reducible] noncomputable def ec53842_1252_1_13358 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 65970698190848) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 65970698190848) ec53842_1252_1_542) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 65970698190848) ec53842_1252_1_542 (ec53842_1252_1_12103 s) (ec53842_1252_1_12588 s)

@[reducible] noncomputable def ec53842_1252_1_13366 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2535301200335566221169387691409408100) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2535301200335566221169387691409408100) ec53842_1252_1_504) :=
  fun (s : Nat) ↦ ec53842_1252_1_660 (ec53842_1252_1_12247 s) (ec53842_1252_1_12760 s)

@[reducible] noncomputable def ec53842_1252_1_13374 :
    Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3486039150627630854304923914368) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3486039150627630854304923914368) ec53842_1252_1_1233) :=
  fun (k d s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3486039150627630854304923914368) ec53842_1252_1_1233 (ec53842_1252_1_11852 s) (ec53842_1252_1_12880 k d)

@[reducible] noncomputable def ec53842_1252_1_13383 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4835703278458516699086896048) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278458516699086896048) ec53842_1252_1_370) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4835703278458516699086896048) ec53842_1252_1_370 (ec53842_1252_1_12199 s) (ec53842_1252_1_12625 s)

@[reducible] noncomputable def ec53842_1252_1_13384 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4792181948952390048795074340884) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4792181948952390048795074340884) ec53842_1252_1_187) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4792181948952390048795074340884) ec53842_1252_1_187 (ec53842_1252_1_11878 s) (ec53842_1252_1_12858 s)

@[reducible] noncomputable def ec53842_1252_1_13385 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 11968365614184828830239969700) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11968365614184828830239969700) ec53842_1252_1_1110) :=
  fun (k s : Nat) ↦ ec53842_1252_1_1614 (ec53842_1252_1_11895 k) (ec53842_1252_1_13051 s)

@[reducible] noncomputable def ec53842_1252_1_13388 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2535301200335566221169387690465689700) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2535301200335566221169387690465689700) ec53842_1252_1_501) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2535301200335566221169387690465689700) ec53842_1252_1_501 ec53842_1252_1_2813 (ec53842_1252_1_13114 s)

@[reducible] noncomputable def ec53842_1252_1_13390 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 950737949639244690543631748020317560) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 950737949639244690543631748020317560) ec53842_1252_1_347) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 950737949639244690543631748020317560) ec53842_1252_1_347 ec53842_1252_1_984 (ec53842_1252_1_13159 s)

@[reducible] noncomputable def ec53842_1252_1_13391 :
    Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3486039150627630854305293009280) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3486039150627630854305293009280) ec53842_1252_1_1301) :=
  fun (k d s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3486039150627630854305293009280) ec53842_1252_1_1301 (ec53842_1252_1_11852 s) (ec53842_1252_1_12867 k d)

@[reducible] noncomputable def ec53842_1252_1_13400 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2369494606444673182552559486000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2369494606444673182552559486000) ec53842_1252_1_1296) :=
  fun (s : Nat) ↦ ec53842_1252_1_1709 (ec53842_1252_1_12317 s) (ec53842_1252_1_12786 s)

@[reducible] noncomputable def ec53842_1252_1_13401 :
    (ι : Type) → Fintype ι → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 217780714829400616626524188132486102384640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 217780714829400616626524188132486102384640) ec53842_1252_1_1431) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 217780714829400616626524188132486102384640) ec53842_1252_1_1431 (ec53842_1252_1_12169 k) (ec53842_1252_1_12667 ι ec_h0 k)

@[reducible] noncomputable def ec53842_1252_1_13403 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec53842_1252_1_62) :=
  fun (s : Nat) ↦ ec53842_1252_1_12614 s (ec53842_1252_1_12550 s)

@[reducible] noncomputable def ec53842_1252_1_13410 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 332124457259796103210141292332006181200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 332124457259796103210141292332006181200) ec53842_1252_1_644) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 332124457259796103210141292332006181200) ec53842_1252_1_644 ec53842_1252_1_2813 (ec53842_1252_1_13132 s)

@[reducible] noncomputable def ec53842_1252_1_13427 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1080891692628018582728) ec53842_1252_1_735 (ec53842_1252_1_13263 s)

@[reducible] noncomputable def ec53842_1252_1_13428 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1208925819614629174771719000800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1208925819614629174771719000800) ec53842_1252_1_1077) :=
  fun (s : Nat) ↦ ec53842_1252_1_1506 (ec53842_1252_1_12175 s) (ec53842_1252_1_12972 s)

@[reducible] noncomputable def ec53842_1252_1_13430 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 158456325028528675049646850028) ec53842_1252_1_678 (ec53842_1252_1_13239 d)

@[reducible] noncomputable def ec53842_1252_1_13434 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14458752802590964930269699481200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14458752802590964930269699481200) ec53842_1252_1_1087) :=
  fun (s : Nat) ↦ ec53842_1252_1_1730 (ec53842_1252_1_11878 s) (ec53842_1252_1_13153 s)

@[reducible] noncomputable def ec53842_1252_1_13442 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 186722937097108572655058948) ec53842_1252_1_687 (ec53842_1252_1_13238 s)

@[reducible] noncomputable def ec53842_1252_1_13444 :
    Nat → Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 21778071482940056827133360095977692463108) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21778071482940056827133360095977692463108) ec53842_1252_1_1163) :=
  fun (S k d s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 21778071482940056827133360095977692463108) ec53842_1252_1_1163 (ec53842_1252_1_343 S) (ec53842_1252_1_13177 k d s)

@[reducible] noncomputable def ec53842_1252_1_13445 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (k : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 36028522141319172) ec53842_1252_1_667 (ec53842_1252_1_13236 k)

@[reducible] noncomputable def ec53842_1252_1_13449 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1006633444) ec53842_1252_1_765 (ec53842_1252_1_13268 s)

@[reducible] noncomputable def ec53842_1252_1_13453 :
    (ι : Type) → Fintype ι → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10883591223599295816002223550863929053282304) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10883591223599295816002223550863929053282304) ec53842_1252_1_656) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (c k : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 10883591223599295816002223550863929053282304) ec53842_1252_1_656 (ec53842_1252_1_12169 k) (ec53842_1252_1_12747 ι ec_h0 c k)

@[reducible] noncomputable def ec53842_1252_1_13456 :
    (ι : Type) → Fintype ι → Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec53842_1252_1_62) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) ↦ ec53842_1252_1_539 (ec53842_1252_1_12183 C c d) (ec53842_1252_1_12988 ι ec_h0 C c d)

@[reducible] noncomputable def ec53842_1252_1_13457 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2535301200335566221169387691409408100) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2535301200335566221169387691409408100) ec53842_1252_1_810) :=
  fun (s : Nat) ↦ ec53842_1252_1_3767 (ec53842_1252_1_13366 s)

@[reducible] noncomputable def ec53842_1252_1_13461 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (k : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2374304925357441124) ec53842_1252_1_816 (ec53842_1252_1_13253 k)

@[reducible] noncomputable def ec53842_1252_1_13462 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 190658605344196358897279427811492541235300) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 190658605344196358897279427811492541235300) ec53842_1252_1_662) :=
  fun (c s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 190658605344196358897279427811492541235300) ec53842_1252_1_662 (ec53842_1252_1_6461 c) (ec53842_1252_1_13116 s)

@[reducible] noncomputable def ec53842_1252_1_13464 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 11805826135181582804451328) ec53842_1252_1_710 (ec53842_1252_1_13260 s)

@[reducible] noncomputable def ec53842_1252_1_13465 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14458752802590964930269699481200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14458752802590964930269699481200) ec53842_1252_1_1087) :=
  fun (s : Nat) ↦ ec53842_1252_1_12265 s (ec53842_1252_1_12896 s)

@[reducible] noncomputable def ec53842_1252_1_13468 :
    (ι : Type) → Fintype ι → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 653336699970331114869681998042718005170274304) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 653336699970331114869681998042718005170274304) ec53842_1252_1_838) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (c k : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 653336699970331114869681998042718005170274304) ec53842_1252_1_838 (ec53842_1252_1_12169 k) (ec53842_1252_1_12766 ι ec_h0 c k)

@[reducible] noncomputable def ec53842_1252_1_13471 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2748758097940004) ec53842_1252_1_704 (ec53842_1252_1_13270 s)

@[reducible] noncomputable def ec53842_1252_1_13472 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2901421967075110019452115606000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2901421967075110019452115606000) ec53842_1252_1_1085) :=
  fun (s : Nat) ↦ ec53842_1252_1_1751 ec53842_1252_1_2813 (ec53842_1252_1_13290 s)

@[reducible] noncomputable def ec53842_1252_1_13475 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) ec53842_1252_1_72) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 28) ec53842_1252_1_72 (ec53842_1252_1_12216 s) (ec53842_1252_1_12703 s)

@[reducible] noncomputable def ec53842_1252_1_13488 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 71229147757380897720100) ec53842_1252_1_759 (ec53842_1252_1_13234 s)

@[reducible] noncomputable def ec53842_1252_1_13492 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 552812744) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 552812744) ec53842_1252_1_557) :=
  fun (k : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 552812744) ec53842_1252_1_557 ec53842_1252_1_4813 (ec53842_1252_1_13252 k)

@[reducible] noncomputable def ec53842_1252_1_13500 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2369494606444673182552559486000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2369494606444673182552559486000) ec53842_1252_1_1734) :=
  fun (s : Nat) ↦ ec53842_1252_1_1920 ec53842_1252_1_3009 (ec53842_1252_1_13400 s)

@[reducible] noncomputable def ec53842_1252_1_13504 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5528191440) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5528191440) ec53842_1252_1_455) :=
  fun (k : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5528191440) ec53842_1252_1_455 ec53842_1252_1_984 (ec53842_1252_1_13272 k)

@[reducible] noncomputable def ec53842_1252_1_13507 :
    (ι : Type) → Fintype ι → Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2140871539058939821703489597506278540679053312) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2140871539058939821703489597506278540679053312) ec53842_1252_1_1757) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2140871539058939821703489597506278540679053312) ec53842_1252_1_1757 (ec53842_1252_1_12130 k) (ec53842_1252_1_12852 ι ec_h0 C c k)

@[reducible] noncomputable def ec53842_1252_1_13509 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 120892581961462917480172400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 120892581961462917480172400) ec53842_1252_1_1160) :=
  fun (s : Nat) ↦ ec53842_1252_1_1641 (ec53842_1252_1_12175 s) (ec53842_1252_1_13106 s)

@[reducible] noncomputable def ec53842_1252_1_13518 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3310089766545638466850400064921246918579400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3310089766545638466850400064921246918579400) ec53842_1252_1_1425) :=
  fun (k s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3310089766545638466850400064921246918579400) ec53842_1252_1_1425 (ec53842_1252_1_12021 s) (ec53842_1252_1_12964 k s)

@[reducible] noncomputable def ec53842_1252_1_13520 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32047368) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32047368) ec53842_1252_1_411) :=
  fun (k : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 32047368) ec53842_1252_1_411 ec53842_1252_1_859 (ec53842_1252_1_13240 k)

@[reducible] noncomputable def ec53842_1252_1_13521 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36229129437284) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36229129437284) ec53842_1252_1_474) :=
  fun (k : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 36229129437284) ec53842_1252_1_474 (ec53842_1252_1_12169 k) (ec53842_1252_1_12828 k)

@[reducible] noncomputable def ec53842_1252_1_13528 :
    (ι : Type) → Fintype ι → Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec53842_1252_1_519) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) ↦ ec53842_1252_1_12254 C c d (ec53842_1252_1_13024 ι ec_h0 C c d)

@[reducible] noncomputable def ec53842_1252_1_13529 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) ec53842_1252_1_468) :=
  fun (s : Nat) ↦ ec53842_1252_1_852 (ec53842_1252_1_12140 s) (ec53842_1252_1_13089 s)

@[reducible] noncomputable def ec53842_1252_1_13542 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 580284393415022003355648484) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 580284393415022003355648484) ec53842_1252_1_550) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 580284393415022003355648484) ec53842_1252_1_550 (ec53842_1252_1_11878 s) (ec53842_1252_1_13183 s)

@[reducible] noncomputable def ec53842_1252_1_13546 :
    (ι : Type) → Fintype ι → Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) ↦ ec53842_1252_1_1195 (ec53842_1252_1_13528 ι ec_h0 C c d)

@[reducible] noncomputable def ec53842_1252_1_13550 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 52612451669628661686064993776) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 52612451669628661686064993776) ec53842_1252_1_530) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 52612451669628661686064993776) ec53842_1252_1_530 (ec53842_1252_1_11852 s) (ec53842_1252_1_13125 s)

@[reducible] noncomputable def ec53842_1252_1_13553 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 65970698190848) ec53842_1252_1_785 (ec53842_1252_1_13358 s)

@[reducible] noncomputable def ec53842_1252_1_13561 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 53192736063043683640934444004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 53192736063043683640934444004) ec53842_1252_1_437) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 53192736063043683640934444004) ec53842_1252_1_437 (ec53842_1252_1_11878 s) (ec53842_1252_1_13131 s)

@[reducible] noncomputable def ec53842_1252_1_13563 :
    (ι : Type) → Fintype ι → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 332306998941393264965510945419558916) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 332306998941393264965510945419558916) ec53842_1252_1_375) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 332306998941393264965510945419558916) ec53842_1252_1_375 (ec53842_1252_1_11774 ι ec_h0) (ec53842_1252_1_13194 ι ec_h0 d)

@[reducible] noncomputable def ec53842_1252_1_13566 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14458752802590964930269699481200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14458752802590964930269699481200) ec53842_1252_1_1087) :=
  fun (s : Nat) ↦ ec53842_1252_1_12265 s (ec53842_1252_1_13139 s)

@[reducible] noncomputable def ec53842_1252_1_13567 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4835703278458516699086896028) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278458516699086896028) ec53842_1252_1_394) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4835703278458516699086896028) ec53842_1252_1_394 (ec53842_1252_1_12138 s) (ec53842_1252_1_12959 s)

@[reducible] noncomputable def ec53842_1252_1_13568 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4835703278458516694630412) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278458516694630412) ec53842_1252_1_485) :=
  fun (k d : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4835703278458516694630412) ec53842_1252_1_485 (ec53842_1252_1_12769 k d) (ec53842_1252_1_12388 k)

@[reducible] noncomputable def ec53842_1252_1_13574 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 950737949639244690543631748020317560) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 950737949639244690543631748020317560) ec53842_1252_1_674) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 950737949639244690543631748020317560) ec53842_1252_1_674 ec53842_1252_1_2813 (ec53842_1252_1_13390 s)

@[reducible] noncomputable def ec53842_1252_1_13576 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 316907814353778891874657632272) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 316907814353778891874657632272) ec53842_1252_1_681) :=
  fun (k d : Nat) ↦ ec53842_1252_1_1169 (ec53842_1252_1_12446 d) (ec53842_1252_1_13022 k d)

@[reducible] noncomputable def ec53842_1252_1_13577 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 380295180068468820119157474066472) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 380295180068468820119157474066472) ec53842_1252_1_403) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 380295180068468820119157474066472) ec53842_1252_1_403 (ec53842_1252_1_12529 s) (ec53842_1252_1_12800 s)

@[reducible] noncomputable def ec53842_1252_1_13585 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4792181948952390048795074340884) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4792181948952390048795074340884) ec53842_1252_1_385) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4792181948952390048795074340884) ec53842_1252_1_385 ec53842_1252_1_576 (ec53842_1252_1_13384 s)

@[reducible] noncomputable def ec53842_1252_1_13589 :
    (ι : Type) → Fintype ι → Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5444517870734991237192767348376622333972) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5444517870734991237192767348376622333972) ec53842_1252_1_1019) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5444517870734991237192767348376622333972) ec53842_1252_1_1019 (ec53842_1252_1_12183 C c d) (ec53842_1252_1_13079 ι ec_h0 C c d)

@[reducible] noncomputable def ec53842_1252_1_13593 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1208925819614629174771719000800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1208925819614629174771719000800) ec53842_1252_1_1077) :=
  fun (k s : Nat) ↦ ec53842_1252_1_1506 (ec53842_1252_1_11895 k) (ec53842_1252_1_13301 s)

@[reducible] noncomputable def ec53842_1252_1_13595 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 34860391506276308510922768384786472) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 34860391506276308510922768384786472) ec53842_1252_1_453) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 34860391506276308510922768384786472) ec53842_1252_1_453 (ec53842_1252_1_12537 s) (ec53842_1252_1_12702 s)

@[reducible] noncomputable def ec53842_1252_1_13596 :
    (ι : Type) → Fintype ι → Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec53842_1252_1_519) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) ↦ ec53842_1252_1_12791 ι ec_h0 C c d (ec53842_1252_1_12882 ι ec_h0 C c d)

@[reducible] noncomputable def ec53842_1252_1_13599 :
    (ι : Type) → Fintype ι → Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec53842_1252_1_519) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) ↦ ec53842_1252_1_11719 ι ec_h0 (ec53842_1252_1_13456 ι ec_h0 C c d)

@[reducible] noncomputable def ec53842_1252_1_13600 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5802843934150220033556480052) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5802843934150220033556480052) ec53842_1252_1_552) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5802843934150220033556480052) ec53842_1252_1_552 (ec53842_1252_1_12297 s) (ec53842_1252_1_12990 s)

@[reducible] noncomputable def ec53842_1252_1_13601 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 126752383275035493939602143762186440) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 126752383275035493939602143762186440) ec53842_1252_1_815) :=
  fun (c s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 126752383275035493939602143762186440) ec53842_1252_1_815 (ec53842_1252_1_614 c) (ec53842_1252_1_13346 c s)

@[reducible] noncomputable def ec53842_1252_1_13603 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 531927360630436836409344000052) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 531927360630436836409344000052) ec53842_1252_1_548) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 531927360630436836409344000052) ec53842_1252_1_548 (ec53842_1252_1_12299 s) (ec53842_1252_1_12930 s)

@[reducible] noncomputable def ec53842_1252_1_13608 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10128528054038388995581923219210440) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10128528054038388995581923219210440) ec53842_1252_1_666) :=
  fun (c s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 10128528054038388995581923219210440) ec53842_1252_1_666 (ec53842_1252_1_614 c) (ec53842_1252_1_13340 c s)

@[reducible] noncomputable def ec53842_1252_1_13609 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83369143549551913809252967399098625141191480000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83369143549551913809252967399098625141191480000) ec53842_1252_1_1005) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 83369143549551913809252967399098625141191480000) ec53842_1252_1_1005 (ec53842_1252_1_239 s) (ec53842_1252_1_13289 s)

@[reducible] noncomputable def ec53842_1252_1_13620 :
    (ι : Type) → Fintype ι → Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) ↦ ec53842_1252_1_1195 (ec53842_1252_1_13596 ι ec_h0 C c d)

@[reducible] noncomputable def ec53842_1252_1_13621 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2901421967075110019452115606000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2901421967075110019452115606000) ec53842_1252_1_1583) :=
  fun (s : Nat) ↦ ec53842_1252_1_1892 (ec53842_1252_1_12299 s) (ec53842_1252_1_13198 s)

@[reducible] noncomputable def ec53842_1252_1_13624 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 332124457259796103210141292332005772000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 332124457259796103210141292332005772000) ec53842_1252_1_702) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 332124457259796103210141292332005772000) ec53842_1252_1_702 (ec53842_1252_1_12247 s) (ec53842_1252_1_13055 s)

@[reducible] noncomputable def ec53842_1252_1_13626 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (k : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 36229129437284) ec53842_1252_1_751 (ec53842_1252_1_13521 k)

@[reducible] noncomputable def ec53842_1252_1_13629 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 169249614746048084468043740) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 169249614746048084468043740) ec53842_1252_1_1264) :=
  fun (k s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 169249614746048084468043740) ec53842_1252_1_1264 (ec53842_1252_1_12169 k) (ec53842_1252_1_13134 k s)

@[reducible] noncomputable def ec53842_1252_1_13640 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) ec53842_1252_1_1221) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) ec53842_1252_1_1221 (ec53842_1252_1_11902 s) (ec53842_1252_1_13279 s)

@[reducible] noncomputable def ec53842_1252_1_13643 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (k : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 552812744) ec53842_1252_1_634 (ec53842_1252_1_13492 k)

@[reducible] noncomputable def ec53842_1252_1_13647 :
    (ι : Type) → Fintype ι → Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) ↦ ec53842_1252_1_1195 (ec53842_1252_1_13599 ι ec_h0 C c d)

@[reducible] noncomputable def ec53842_1252_1_13651 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) ec53842_1252_1_1033) :=
  fun (d : Nat) ↦ ec53842_1252_1_1478 (ec53842_1252_1_12212 d) (ec53842_1252_1_13317 d)

@[reducible] noncomputable def ec53842_1252_1_13653 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5802843934150220033556480120) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5802843934150220033556480120) ec53842_1252_1_467) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5802843934150220033556480120) ec53842_1252_1_467 (ec53842_1252_1_12297 s) (ec53842_1252_1_13185 s)

@[reducible] noncomputable def ec53842_1252_1_13654 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 580284393415022003355648484) ec53842_1252_1_758 (ec53842_1252_1_13542 s)

@[reducible] noncomputable def ec53842_1252_1_13658 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2176066475306332514589087402000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2176066475306332514589087402000) ec53842_1252_1_1095) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2176066475306332514589087402000) ec53842_1252_1_1095 (ec53842_1252_1_12082 s) (ec53842_1252_1_13225 s)

@[reducible] noncomputable def ec53842_1252_1_13660 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 33849922949209616893608014800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 33849922949209616893608014800) ec53842_1252_1_1711) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 33849922949209616893608014800) ec53842_1252_1_1711 (ec53842_1252_1_12086 s) (ec53842_1252_1_13229 s)

@[reducible] noncomputable def ec53842_1252_1_13661 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1208925819614629174771719000800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1208925819614629174771719000800) ec53842_1252_1_1375) :=
  fun (k s : Nat) ↦ ec53842_1252_1_2026 (ec53842_1252_1_11895 k) (ec53842_1252_1_13428 s)

@[reducible] noncomputable def ec53842_1252_1_13662 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5528191440) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5528191440) ec53842_1252_1_718) :=
  fun (k : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5528191440) ec53842_1252_1_718 ec53842_1252_1_2813 (ec53842_1252_1_13504 k)

@[reducible] noncomputable def ec53842_1252_1_13664 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 483570327845851669908689606400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 483570327845851669908689606400) ec53842_1252_1_365) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 483570327845851669908689606400) ec53842_1252_1_365 (ec53842_1252_1_12299 s) (ec53842_1252_1_13178 s)

@[reducible] noncomputable def ec53842_1252_1_13665 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20615485181679236) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20615485181679236) ec53842_1252_1_1417) :=
  fun (k s : Nat) ↦ ec53842_1252_1_2099 (ec53842_1252_1_12320 s) (ec53842_1252_1_13250 k s)

@[reducible] noncomputable def ec53842_1252_1_13666 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32047368) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32047368) ec53842_1252_1_836) :=
  fun (k : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 32047368) ec53842_1252_1_836 ec53842_1252_1_2752 (ec53842_1252_1_13520 k)

@[reducible] noncomputable def ec53842_1252_1_13673 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 53192736063043683640934444004) ec53842_1252_1_736 (ec53842_1252_1_13561 s)

@[reducible] noncomputable def ec53842_1252_1_13685 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14458752802590964930269699481200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14458752802590964930269699481200) ec53842_1252_1_1624) :=
  fun (k s : Nat) ↦ ec53842_1252_1_12010 k (ec53842_1252_1_13465 s)

@[reducible] noncomputable def ec53842_1252_1_13690 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2535301200335566221169387691409408100) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2535301200335566221169387691409408100) ec53842_1252_1_1125) :=
  fun (s : Nat) ↦ ec53842_1252_1_1397 (ec53842_1252_1_11878 s) (ec53842_1252_1_13457 s)

@[reducible] noncomputable def ec53842_1252_1_13693 :
    Nat → Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 21778071482940056827133360095977692463108) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21778071482940056827133360095977692463108) ec53842_1252_1_1738) :=
  fun (S k d s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 21778071482940056827133360095977692463108) ec53842_1252_1_1738 (ec53842_1252_1_4475 S) (ec53842_1252_1_13444 S k d s)

@[reducible] noncomputable def ec53842_1252_1_13695 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2369494606444673182552559486000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2369494606444673182552559486000) ec53842_1252_1_2073) :=
  fun (s : Nat) ↦ ec53842_1252_1_2143 (ec53842_1252_1_12209 s) (ec53842_1252_1_13293 s)

@[reducible] noncomputable def ec53842_1252_1_13696 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5270916573519783202004673083600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5270916573519783202004673083600) ec53842_1252_1_480) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5270916573519783202004673083600) ec53842_1252_1_480 (ec53842_1252_1_12299 s) (ec53842_1252_1_13135 s)

@[reducible] noncomputable def ec53842_1252_1_13701 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 531927360630436836409344000120) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 531927360630436836409344000120) ec53842_1252_1_448) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 531927360630436836409344000120) ec53842_1252_1_448 (ec53842_1252_1_12299 s) (ec53842_1252_1_13140 s)

@[reducible] noncomputable def ec53842_1252_1_13703 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14458752802590964930269699481200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14458752802590964930269699481200) ec53842_1252_1_1624) :=
  fun (k s : Nat) ↦ ec53842_1252_1_12010 k (ec53842_1252_1_13434 s)

@[reducible] noncomputable def ec53842_1252_1_13709 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) ec53842_1252_1_731) :=
  fun (s : Nat) ↦ ec53842_1252_1_1118 (ec53842_1252_1_11832 s) (ec53842_1252_1_13529 s)

@[reducible] noncomputable def ec53842_1252_1_13711 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 120892581961462917480172400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 120892581961462917480172400) ec53842_1252_1_1377) :=
  fun (k s : Nat) ↦ ec53842_1252_1_2068 (ec53842_1252_1_11895 k) (ec53842_1252_1_13509 s)

@[reducible] noncomputable def ec53842_1252_1_13712 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7229376401295482465134849740800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7229376401295482465134849740800) ec53842_1252_1_1270) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7229376401295482465134849740800) ec53842_1252_1_1270 (ec53842_1252_1_12209 s) (ec53842_1252_1_13274 s)

@[reducible] noncomputable def ec53842_1252_1_13713 :
    (ι : Type) → Fintype ι → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 217780714829400616626524188132486102384640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 217780714829400616626524188132486102384640) ec53842_1252_1_1874) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 217780714829400616626524188132486102384640) ec53842_1252_1_1874 (ec53842_1252_1_11878 s) (ec53842_1252_1_13401 ι ec_h0 k)

@[reducible] noncomputable def ec53842_1252_1_13717 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4835703278458516699086896028) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278458516699086896028) ec53842_1252_1_793) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4835703278458516699086896028) ec53842_1252_1_793 ec53842_1252_1_2752 (ec53842_1252_1_13567 s)

@[reducible] noncomputable def ec53842_1252_1_13718 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 332124457259796103210141292332006181200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 332124457259796103210141292332006181200) ec53842_1252_1_1156) :=
  fun (k s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 332124457259796103210141292332006181200) ec53842_1252_1_1156 (ec53842_1252_1_11895 k) (ec53842_1252_1_13410 s)

@[reducible] noncomputable def ec53842_1252_1_13721 :
    (ι : Type) → Fintype ι → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 332306998941393264965510945419558916) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 332306998941393264965510945419558916) ec53842_1252_1_661) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 332306998941393264965510945419558916) ec53842_1252_1_661 ec53842_1252_1_2752 (ec53842_1252_1_13563 ι ec_h0 d)

@[reducible] noncomputable def ec53842_1252_1_13724 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1208925819614629174771724000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1208925819614629174771724000) ec53842_1252_1_1214) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1208925819614629174771724000) ec53842_1252_1_1214 (ec53842_1252_1_12120 s) (ec53842_1252_1_13275 s)

@[reducible] noncomputable def ec53842_1252_1_13725 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2901421967075110019452115606000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2901421967075110019452115606000) ec53842_1252_1_1863) :=
  fun (s : Nat) ↦ ec53842_1252_1_2198 (ec53842_1252_1_12537 s) (ec53842_1252_1_13228 s)

@[reducible] noncomputable def ec53842_1252_1_13726 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5802843934150220033556480052) ec53842_1252_1_723 (ec53842_1252_1_13600 s)

@[reducible] noncomputable def ec53842_1252_1_13728 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 531927360630436836409344000052) ec53842_1252_1_796 (ec53842_1252_1_13603 s)

@[reducible] noncomputable def ec53842_1252_1_13729 :
    Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3486039150627630854305293009280) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3486039150627630854305293009280) ec53842_1252_1_1778) :=
  fun (k d s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3486039150627630854305293009280) ec53842_1252_1_1778 (ec53842_1252_1_11842 k) (ec53842_1252_1_13391 k d s)

@[reducible] noncomputable def ec53842_1252_1_13732 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2369494606444673182552559486000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2369494606444673182552559486000) ec53842_1252_1_2073) :=
  fun (s : Nat) ↦ ec53842_1252_1_2143 (ec53842_1252_1_11878 s) (ec53842_1252_1_13500 s)

@[reducible] noncomputable def ec53842_1252_1_13740 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 144587528025909649302696994808) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 144587528025909649302696994808) ec53842_1252_1_669) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 144587528025909649302696994808) ec53842_1252_1_669 (ec53842_1252_1_12209 s) (ec53842_1252_1_13247 s)

@[reducible] noncomputable def ec53842_1252_1_13741 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6247538564456075083043115016763868285252403200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6247538564456075083043115016763868285252403200) ec53842_1252_1_641) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6247538564456075083043115016763868285252403200) ec53842_1252_1_641 (ec53842_1252_1_12411 s) (ec53842_1252_1_13186 s)

@[reducible] noncomputable def ec53842_1252_1_13749 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 34860391506276308510922768384786472) ec53842_1252_1_831 (ec53842_1252_1_13595 s)

@[reducible] noncomputable def ec53842_1252_1_13750 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 11968365614184828830239969700) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11968365614184828830239969700) ec53842_1252_1_1631) :=
  fun (k s : Nat) ↦ ec53842_1252_1_2063 (ec53842_1252_1_12169 k) (ec53842_1252_1_13385 k s)

@[reducible] noncomputable def ec53842_1252_1_13751 :
    Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3486039150627630854304923914368) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3486039150627630854304923914368) ec53842_1252_1_1464) :=
  fun (k d s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3486039150627630854304923914368) ec53842_1252_1_1464 (ec53842_1252_1_11842 k) (ec53842_1252_1_13374 k d s)

@[reducible] noncomputable def ec53842_1252_1_13755 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 380295180068468820119157474066472) ec53842_1252_1_817 (ec53842_1252_1_13577 s)

@[reducible] noncomputable def ec53842_1252_1_13762 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (k s : Nat) ↦ ec53842_1252_1_2272 (ec53842_1252_1_13750 k s)

@[reducible] noncomputable def ec53842_1252_1_13764 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2535301200335566221169387691409408100) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2535301200335566221169387691409408100) ec53842_1252_1_1125) :=
  fun (s : Nat) ↦ ec53842_1252_1_1397 (ec53842_1252_1_12466 s) (ec53842_1252_1_13341 s)

@[reducible] noncomputable def ec53842_1252_1_13767 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 316912650057057350099298156548) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 316912650057057350099298156548) ec53842_1252_1_443) :=
  fun (k d : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 316912650057057350099298156548) ec53842_1252_1_443 (ec53842_1252_1_12769 k d) (ec53842_1252_1_12950 k d)

@[reducible] noncomputable def ec53842_1252_1_13774 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14458752802590964930269699481200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14458752802590964930269699481200) ec53842_1252_1_1624) :=
  fun (k s : Nat) ↦ ec53842_1252_1_12010 k (ec53842_1252_1_13566 s)

@[reducible] noncomputable def ec53842_1252_1_13782 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec53842_1252_1_62) :=
  fun (s : Nat) ↦ ec53842_1252_1_12614 s (ec53842_1252_1_13266 s)

@[reducible] noncomputable def ec53842_1252_1_13787 :
    Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 190658605344196358897279427811492541235300) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 190658605344196358897279427811492541235300) ec53842_1252_1_1073) :=
  fun (c k s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 190658605344196358897279427811492541235300) ec53842_1252_1_1073 (ec53842_1252_1_11895 k) (ec53842_1252_1_13462 c s)

@[reducible] noncomputable def ec53842_1252_1_13793 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec53842_1252_1_1638 (ec53842_1252_1_13640 s)

@[reducible] noncomputable def ec53842_1252_1_13797 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (k : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5528191440) ec53842_1252_1_1034 (ec53842_1252_1_13662 k)

@[reducible] noncomputable def ec53842_1252_1_13802 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 24) ec53842_1252_1_1533 (ec53842_1252_1_13651 d)

@[reducible] noncomputable def ec53842_1252_1_13806 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4835703278458516699086896048) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278458516699086896048) ec53842_1252_1_738) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4835703278458516699086896048) ec53842_1252_1_738 (ec53842_1252_1_12200 s) (ec53842_1252_1_13383 s)

@[reducible] noncomputable def ec53842_1252_1_13807 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (k : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 32047368) ec53842_1252_1_1175 (ec53842_1252_1_13666 k)

@[reducible] noncomputable def ec53842_1252_1_13814 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2535301200335566221169387690465689700) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2535301200335566221169387690465689700) ec53842_1252_1_798) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2535301200335566221169387690465689700) ec53842_1252_1_798 (ec53842_1252_1_12175 s) (ec53842_1252_1_13388 s)

@[reducible] noncomputable def ec53842_1252_1_13819 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 332124457259796103210141292332005772000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 332124457259796103210141292332005772000) ec53842_1252_1_1126) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 332124457259796103210141292332005772000) ec53842_1252_1_1126 ec53842_1252_1_2813 (ec53842_1252_1_13624 s)

@[reducible] noncomputable def ec53842_1252_1_13828 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2535301200335566221169387690360832100) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2535301200335566221169387690360832100) ec53842_1252_1_722) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2535301200335566221169387690360832100) ec53842_1252_1_722 (ec53842_1252_1_12175 s) (ec53842_1252_1_13355 s)

@[reducible] noncomputable def ec53842_1252_1_13833 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3310089766545638466850400064921246918579400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3310089766545638466850400064921246918579400) ec53842_1252_1_1991) :=
  fun (k s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3310089766545638466850400064921246918579400) ec53842_1252_1_1991 (ec53842_1252_1_11895 k) (ec53842_1252_1_13518 k s)

@[reducible] noncomputable def ec53842_1252_1_13847 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2535301200335566221169387691409408100) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2535301200335566221169387691409408100) ec53842_1252_1_1406) :=
  fun (s : Nat) ↦ ec53842_1252_1_1964 ec53842_1252_1_3009 (ec53842_1252_1_13764 s)

@[reducible] noncomputable def ec53842_1252_1_13860 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 531927360630436836409344000120) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 531927360630436836409344000120) ec53842_1252_1_851) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 531927360630436836409344000120) ec53842_1252_1_851 ec53842_1252_1_3009 (ec53842_1252_1_13701 s)

@[reducible] noncomputable def ec53842_1252_1_13863 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5802843934150220033556480120) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5802843934150220033556480120) ec53842_1252_1_757) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5802843934150220033556480120) ec53842_1252_1_757 ec53842_1252_1_3009 (ec53842_1252_1_13653 s)

@[reducible] noncomputable def ec53842_1252_1_13864 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2901421967075110019452115606000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2901421967075110019452115606000) ec53842_1252_1_1583) :=
  fun (s : Nat) ↦ ec53842_1252_1_1892 (ec53842_1252_1_12411 s) (ec53842_1252_1_13472 s)

@[reducible] noncomputable def ec53842_1252_1_13873 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4835703278458516699086877600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278458516699086877600) ec53842_1252_1_1150) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4835703278458516699086877600) ec53842_1252_1_1150 (ec53842_1252_1_12458 s) (ec53842_1252_1_13299 s)

@[reducible] noncomputable def ec53842_1252_1_13877 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 26596368031521841844977711600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26596368031521841844977711600) ec53842_1252_1_1133) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 26596368031521841844977711600) ec53842_1252_1_1133 (ec53842_1252_1_12458 s) (ec53842_1252_1_13284 s)

@[reducible] noncomputable def ec53842_1252_1_13885 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2901421967075110019452115606000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2901421967075110019452115606000) ec53842_1252_1_1863) :=
  fun (s : Nat) ↦ ec53842_1252_1_2198 (ec53842_1252_1_11878 s) (ec53842_1252_1_13621 s)

@[reducible] noncomputable def ec53842_1252_1_13893 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20615485181679236) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20615485181679236) ec53842_1252_1_1846) :=
  fun (k s : Nat) ↦ ec53842_1252_1_2244 (ec53842_1252_1_11886 s) (ec53842_1252_1_13665 k s)

@[reducible] noncomputable def ec53842_1252_1_13894 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3600127704648171500445806374896543088) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3600127704648171500445806374896543088) ec53842_1252_1_1469) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3600127704648171500445806374896543088) ec53842_1252_1_1469 (ec53842_1252_1_12466 s) (ec53842_1252_1_13357 s)

@[reducible] noncomputable def ec53842_1252_1_13895 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (k d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 316912650057057350099298156548) ec53842_1252_1_818 (ec53842_1252_1_13767 k d)

@[reducible] noncomputable def ec53842_1252_1_13899 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1208925819614629174771719000800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1208925819614629174771719000800) ec53842_1252_1_1375) :=
  fun (k s : Nat) ↦ ec53842_1252_1_2026 (ec53842_1252_1_12169 k) (ec53842_1252_1_13593 k s)

@[reducible] noncomputable def ec53842_1252_1_13901 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6247538564456075083043115016763868285252403200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6247538564456075083043115016763868285252403200) ec53842_1252_1_1207) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6247538564456075083043115016763868285252403200) ec53842_1252_1_1207 ec53842_1252_1_3009 (ec53842_1252_1_13741 s)

@[reducible] noncomputable def ec53842_1252_1_13905 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2535301200335566221169387691409408100) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2535301200335566221169387691409408100) ec53842_1252_1_1981) :=
  fun (s : Nat) ↦ ec53842_1252_1_2327 ec53842_1252_1_5881 (ec53842_1252_1_13847 s)

@[reducible] noncomputable def ec53842_1252_1_13906 :
    (ι : Type) → Fintype ι → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10883591223599295816002223550863929053282304) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10883591223599295816002223550863929053282304) ec53842_1252_1_1279) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (c k : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 10883591223599295816002223550863929053282304) ec53842_1252_1_1279 (ec53842_1252_1_12414 k) (ec53842_1252_1_13453 ι ec_h0 c k)

@[reducible] noncomputable def ec53842_1252_1_13908 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) ec53842_1252_1_486) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 28) ec53842_1252_1_486 (ec53842_1252_1_12393 s) (ec53842_1252_1_13475 s)

@[reducible] noncomputable def ec53842_1252_1_13909 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4835703278458516699086880) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278458516699086880) ec53842_1252_1_1094) :=
  fun (k d : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4835703278458516699086880) ec53842_1252_1_1094 (ec53842_1252_1_12769 k d) (ec53842_1252_1_13243 k)

@[reducible] noncomputable def ec53842_1252_1_13910 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 52612451669628661686064993776) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 52612451669628661686064993776) ec53842_1252_1_676) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 52612451669628661686064993776) ec53842_1252_1_676 (ec53842_1252_1_12103 s) (ec53842_1252_1_13550 s)

@[reducible] noncomputable def ec53842_1252_1_13911 :
    (ι : Type) → Fintype ι → Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5444517870734991237192767348376622333972) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5444517870734991237192767348376622333972) ec53842_1252_1_1777) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5444517870734991237192767348376622333972) ec53842_1252_1_1777 (ec53842_1252_1_12009 ι ec_h0 C c) (ec53842_1252_1_13589 ι ec_h0 C c d)

@[reducible] noncomputable def ec53842_1252_1_13913 :
    (ι : Type) → Fintype ι → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 653336699970331114869681998042718005170274304) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 653336699970331114869681998042718005170274304) ec53842_1252_1_1190) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (c k : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 653336699970331114869681998042718005170274304) ec53842_1252_1_1190 (ec53842_1252_1_12414 k) (ec53842_1252_1_13468 ι ec_h0 c k)

@[reducible] noncomputable def ec53842_1252_1_13915 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2901421967075110019452115606000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2901421967075110019452115606000) ec53842_1252_1_1863) :=
  fun (s : Nat) ↦ ec53842_1252_1_2198 ec53842_1252_1_3009 (ec53842_1252_1_13864 s)

@[reducible] noncomputable def ec53842_1252_1_13920 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2369494606444673182552559486000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2369494606444673182552559486000) ec53842_1252_1_2213) :=
  fun (s : Nat) ↦ ec53842_1252_1_2470 (ec53842_1252_1_12192 s) (ec53842_1252_1_13695 s)

@[reducible] noncomputable def ec53842_1252_1_13923 :
    (ι : Type) → Fintype ι → Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2140871539058939821703489597506278540679053312) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2140871539058939821703489597506278540679053312) ec53842_1252_1_1911) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2140871539058939821703489597506278540679053312) ec53842_1252_1_1911 (ec53842_1252_1_12400 k) (ec53842_1252_1_13507 ι ec_h0 C c k)

@[reducible] noncomputable def ec53842_1252_1_13924 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 531927360630436836409344000120) ec53842_1252_1_1041 (ec53842_1252_1_13860 s)

@[reducible] noncomputable def ec53842_1252_1_13926 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 483570327845851669908689606400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 483570327845851669908689606400) ec53842_1252_1_855) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 483570327845851669908689606400) ec53842_1252_1_855 (ec53842_1252_1_11878 s) (ec53842_1252_1_13664 s)

@[reducible] noncomputable def ec53842_1252_1_13928 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14458752802590964930269699481200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14458752802590964930269699481200) ec53842_1252_1_2057) :=
  fun (k s : Nat) ↦ ec53842_1252_1_12251 k (ec53842_1252_1_13685 k s)

@[reducible] noncomputable def ec53842_1252_1_13929 :
    Nat → Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 21778071482940056827133360095977692463108) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21778071482940056827133360095977692463108) ec53842_1252_1_2096) :=
  fun (S k d s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 21778071482940056827133360095977692463108) ec53842_1252_1_2096 (ec53842_1252_1_11842 k) (ec53842_1252_1_13693 S k d s)

@[reducible] noncomputable def ec53842_1252_1_13932 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4835703278458516699086896048) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278458516699086896048) ec53842_1252_1_1250) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4835703278458516699086896048) ec53842_1252_1_1250 ec53842_1252_1_2752 (ec53842_1252_1_13806 s)

@[reducible] noncomputable def ec53842_1252_1_13936 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5270916573519783202004673083600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5270916573519783202004673083600) ec53842_1252_1_828) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5270916573519783202004673083600) ec53842_1252_1_828 (ec53842_1252_1_11878 s) (ec53842_1252_1_13696 s)

@[reducible] noncomputable def ec53842_1252_1_13937 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5802843934150220033556480120) ec53842_1252_1_1166 (ec53842_1252_1_13863 s)

@[reducible] noncomputable def ec53842_1252_1_13938 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2535301200335566221169387691409408100) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2535301200335566221169387691409408100) ec53842_1252_1_1406) :=
  fun (s : Nat) ↦ ec53842_1252_1_1964 (ec53842_1252_1_12175 s) (ec53842_1252_1_13690 s)

@[reducible] noncomputable def ec53842_1252_1_13939 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2176066475306332514589087402000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2176066475306332514589087402000) ec53842_1252_1_1515) :=
  fun (k s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2176066475306332514589087402000) ec53842_1252_1_1515 (ec53842_1252_1_11895 k) (ec53842_1252_1_13658 s)

@[reducible] noncomputable def ec53842_1252_1_13940 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4792181948952390048795074340884) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4792181948952390048795074340884) ec53842_1252_1_833) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4792181948952390048795074340884) ec53842_1252_1_833 (ec53842_1252_1_12120 s) (ec53842_1252_1_13585 s)

@[reducible] noncomputable def ec53842_1252_1_13945 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14458752802590964930269699481200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14458752802590964930269699481200) ec53842_1252_1_2057) :=
  fun (k s : Nat) ↦ ec53842_1252_1_12251 k (ec53842_1252_1_13703 k s)

@[reducible] noncomputable def ec53842_1252_1_13946 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1208925819614629174771719000800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1208925819614629174771719000800) ec53842_1252_1_2004) :=
  fun (k s : Nat) ↦ ec53842_1252_1_2206 (ec53842_1252_1_12169 k) (ec53842_1252_1_13661 k s)

@[reducible] noncomputable def ec53842_1252_1_13947 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 316907814353778891874657632272) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 316907814353778891874657632272) ec53842_1252_1_1055) :=
  fun (k d : Nat) ↦ ec53842_1252_1_1768 (ec53842_1252_1_12376 k d) (ec53842_1252_1_13576 k d)

@[reducible] noncomputable def ec53842_1252_1_13956 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2369494606444673182552559486000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2369494606444673182552559486000) ec53842_1252_1_2213) :=
  fun (s : Nat) ↦ ec53842_1252_1_2470 (ec53842_1252_1_12209 s) (ec53842_1252_1_13732 s)

@[reducible] noncomputable def ec53842_1252_1_13957 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 950737949639244690543631748020317560) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 950737949639244690543631748020317560) ec53842_1252_1_1227) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 950737949639244690543631748020317560) ec53842_1252_1_1227 (ec53842_1252_1_12247 s) (ec53842_1252_1_13574 s)

@[reducible] noncomputable def ec53842_1252_1_13961 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 120892581961462917480172400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 120892581961462917480172400) ec53842_1252_1_1840) :=
  fun (k s : Nat) ↦ ec53842_1252_1_2283 (ec53842_1252_1_12169 k) (ec53842_1252_1_13711 k s)

@[reducible] noncomputable def ec53842_1252_1_13966 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4835703278458516694630412) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278458516694630412) ec53842_1252_1_700) :=
  fun (k d : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4835703278458516694630412) ec53842_1252_1_700 (ec53842_1252_1_12446 d) (ec53842_1252_1_13568 k d)

@[reducible] noncomputable def ec53842_1252_1_13967 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1208925819614629174771724000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1208925819614629174771724000) ec53842_1252_1_1770) :=
  fun (k s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1208925819614629174771724000) ec53842_1252_1_1770 (ec53842_1252_1_11895 k) (ec53842_1252_1_13724 s)

@[reducible] noncomputable def ec53842_1252_1_13971 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 144587528025909649302696994808) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 144587528025909649302696994808) ec53842_1252_1_1260) :=
  fun (k s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 144587528025909649302696994808) ec53842_1252_1_1260 (ec53842_1252_1_11895 k) (ec53842_1252_1_13740 s)

@[reducible] noncomputable def ec53842_1252_1_13973 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (k s : Nat) ↦ ec53842_1252_1_2386 (ec53842_1252_1_13945 k s)

@[reducible] noncomputable def ec53842_1252_1_13984 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 26596368031521841844977711600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26596368031521841844977711600) ec53842_1252_1_1743) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 26596368031521841844977711600) ec53842_1252_1_1743 ec53842_1252_1_3009 (ec53842_1252_1_13877 s)

@[reducible] noncomputable def ec53842_1252_1_13988 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (k s : Nat) ↦ ec53842_1252_1_2458 (ec53842_1252_1_13946 k s)

@[reducible] noncomputable def ec53842_1252_1_13989 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (k s : Nat) ↦ ec53842_1252_1_2386 (ec53842_1252_1_13928 k s)

@[reducible] noncomputable def ec53842_1252_1_13996 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7229376401295482465134849740800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7229376401295482465134849740800) ec53842_1252_1_1648) :=
  fun (k s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7229376401295482465134849740800) ec53842_1252_1_1648 (ec53842_1252_1_11895 k) (ec53842_1252_1_13712 s)

@[reducible] noncomputable def ec53842_1252_1_14000 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 33849922949209616893608014800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 33849922949209616893608014800) ec53842_1252_1_1858) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 33849922949209616893608014800) ec53842_1252_1_1858 (ec53842_1252_1_12161 s) (ec53842_1252_1_13660 s)

@[reducible] noncomputable def ec53842_1252_1_14011 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14458752802590964930269699481200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14458752802590964930269699481200) ec53842_1252_1_2057) :=
  fun (k s : Nat) ↦ ec53842_1252_1_12251 k (ec53842_1252_1_13774 k s)

@[reducible] noncomputable def ec53842_1252_1_14014 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) ec53842_1252_1_1033) :=
  fun (s : Nat) ↦ ec53842_1252_1_1478 (ec53842_1252_1_12249 s) (ec53842_1252_1_13709 s)

@[reducible] noncomputable def ec53842_1252_1_14016 :
    Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 190658605344196358897279427811492541235300) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 190658605344196358897279427811492541235300) ec53842_1252_1_1376) :=
  fun (c k s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 190658605344196358897279427811492541235300) ec53842_1252_1_1376 (ec53842_1252_1_11868 s) (ec53842_1252_1_13787 c k s)

@[reducible] noncomputable def ec53842_1252_1_14020 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (k s : Nat) ↦ ec53842_1252_1_2507 (ec53842_1252_1_13961 k s)

@[reducible] noncomputable def ec53842_1252_1_14022 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec53842_1252_1_519) :=
  fun (s : Nat) ↦ ec53842_1252_1_684 (ec53842_1252_1_12166 s) (ec53842_1252_1_13782 s)

@[reducible] noncomputable def ec53842_1252_1_14027 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2901421967075110019452115606000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2901421967075110019452115606000) ec53842_1252_1_2305) :=
  fun (s : Nat) ↦ ec53842_1252_1_2392 (ec53842_1252_1_12299 s) (ec53842_1252_1_13725 s)

@[reducible] noncomputable def ec53842_1252_1_14032 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec53842_1252_1_519) :=
  fun (s : Nat) ↦ ec53842_1252_1_13146 s (ec53842_1252_1_13403 s)

@[reducible] noncomputable def ec53842_1252_1_14037 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 332124457259796103210141292332006181200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 332124457259796103210141292332006181200) ec53842_1252_1_1746) :=
  fun (k s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 332124457259796103210141292332006181200) ec53842_1252_1_1746 (ec53842_1252_1_12169 k) (ec53842_1252_1_13718 k s)

@[reducible] noncomputable def ec53842_1252_1_14039 :
    Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3486039150627630854305293009280) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3486039150627630854305293009280) ec53842_1252_1_1927) :=
  fun (k d s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3486039150627630854305293009280) ec53842_1252_1_1927 (ec53842_1252_1_12130 k) (ec53842_1252_1_13729 k d s)

@[reducible] noncomputable def ec53842_1252_1_14047 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6247538564456075083043115016763868285252403200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6247538564456075083043115016763868285252403200) ec53842_1252_1_1613) :=
  fun (c s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6247538564456075083043115016763868285252403200) ec53842_1252_1_1613 (ec53842_1252_1_6461 c) (ec53842_1252_1_13901 s)

@[reducible] noncomputable def ec53842_1252_1_14049 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4835703278458516699086896028) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278458516699086896028) ec53842_1252_1_1192) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4835703278458516699086896028) ec53842_1252_1_1192 (ec53842_1252_1_12088 s) (ec53842_1252_1_13717 s)

@[reducible] noncomputable def ec53842_1252_1_14057 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 126752383275035493939602143762186440) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 126752383275035493939602143762186440) ec53842_1252_1_1021) :=
  fun (c s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 126752383275035493939602143762186440) ec53842_1252_1_1021 (ec53842_1252_1_12537 s) (ec53842_1252_1_13601 c s)

@[reducible] noncomputable def ec53842_1252_1_14058 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (k s : Nat) ↦ ec53842_1252_1_2386 (ec53842_1252_1_14011 k s)

@[reducible] noncomputable def ec53842_1252_1_14061 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2535301200335566221169387690465689700) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2535301200335566221169387690465689700) ec53842_1252_1_1287) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2535301200335566221169387690465689700) ec53842_1252_1_1287 (ec53842_1252_1_11878 s) (ec53842_1252_1_13814 s)

@[reducible] noncomputable def ec53842_1252_1_14066 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (s : Nat) ↦ ec53842_1252_1_1195 (ec53842_1252_1_14032 s)

@[reducible] noncomputable def ec53842_1252_1_14074 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10128528054038388995581923219210440) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10128528054038388995581923219210440) ec53842_1252_1_1065) :=
  fun (c s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 10128528054038388995581923219210440) ec53842_1252_1_1065 (ec53842_1252_1_12529 s) (ec53842_1252_1_13608 c s)

@[reducible] noncomputable def ec53842_1252_1_14075 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2535301200335566221169387690360832100) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2535301200335566221169387690360832100) ec53842_1252_1_1228) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2535301200335566221169387690360832100) ec53842_1252_1_1228 (ec53842_1252_1_11878 s) (ec53842_1252_1_13828 s)

@[reducible] noncomputable def ec53842_1252_1_14076 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (s : Nat) ↦ ec53842_1252_1_1195 (ec53842_1252_1_14022 s)

@[reducible] noncomputable def ec53842_1252_1_14082 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (k d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4835703278458516694630412) ec53842_1252_1_1234 (ec53842_1252_1_13966 k d)

@[reducible] noncomputable def ec53842_1252_1_14101 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5270916573519783202004673083600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5270916573519783202004673083600) ec53842_1252_1_1278) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5270916573519783202004673083600) ec53842_1252_1_1278 ec53842_1252_1_984 (ec53842_1252_1_13936 s)

@[reducible] noncomputable def ec53842_1252_1_14102 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4792181948952390048795074340884) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4792181948952390048795074340884) ec53842_1252_1_1039) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4792181948952390048795074340884) ec53842_1252_1_1039 ec53842_1252_1_984 (ec53842_1252_1_13940 s)

@[reducible] noncomputable def ec53842_1252_1_14108 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2901421967075110019452115606000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2901421967075110019452115606000) ec53842_1252_1_2305) :=
  fun (s : Nat) ↦ ec53842_1252_1_2392 (ec53842_1252_1_11878 s) (ec53842_1252_1_13915 s)

@[reducible] noncomputable def ec53842_1252_1_14117 :
    (ι : Type) → Fintype ι → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 217780714829400616626524188132486102384640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 217780714829400616626524188132486102384640) ec53842_1252_1_2139) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 217780714829400616626524188132486102384640) ec53842_1252_1_2139 (ec53842_1252_1_12414 k) (ec53842_1252_1_13713 ι ec_h0 k s)

@[reducible] noncomputable def ec53842_1252_1_14123 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20615485181679236) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20615485181679236) ec53842_1252_1_2202) :=
  fun (k s : Nat) ↦ ec53842_1252_1_2533 (ec53842_1252_1_12182 s) (ec53842_1252_1_13893 k s)

@[reducible] noncomputable def ec53842_1252_1_14125 :
    (ι : Type) → Fintype ι → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 332306998941393264965510945419558916) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 332306998941393264965510945419558916) ec53842_1252_1_1058) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 332306998941393264965510945419558916) ec53842_1252_1_1058 (ec53842_1252_1_12354 d) (ec53842_1252_1_13721 ι ec_h0 d)

@[reducible] noncomputable def ec53842_1252_1_14127 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2369494606444673182552559486000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2369494606444673182552559486000) ec53842_1252_1_2361) :=
  fun (k s : Nat) ↦ ec53842_1252_1_11973 k (ec53842_1252_1_13920 s)

@[reducible] noncomputable def ec53842_1252_1_14128 :
    Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 316907814353778891874657632272) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 316907814353778891874657632272) ec53842_1252_1_1467) :=
  fun (k d s : Nat) ↦ ec53842_1252_1_2032 (ec53842_1252_1_11852 s) (ec53842_1252_1_13947 k d)

@[reducible] noncomputable def ec53842_1252_1_14129 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3310089766545638466850400064921246918579400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3310089766545638466850400064921246918579400) ec53842_1252_1_2247) :=
  fun (k s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3310089766545638466850400064921246918579400) ec53842_1252_1_2247 (ec53842_1252_1_12169 k) (ec53842_1252_1_13833 k s)

@[reducible] noncomputable def ec53842_1252_1_14135 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1208925819614629174771719000800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1208925819614629174771719000800) ec53842_1252_1_2004) :=
  fun (k s : Nat) ↦ ec53842_1252_1_2206 (ec53842_1252_1_12175 s) (ec53842_1252_1_13899 k s)

@[reducible] noncomputable def ec53842_1252_1_14138 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2535301200335566221169387691409408100) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2535301200335566221169387691409408100) ec53842_1252_1_2280) :=
  fun (s : Nat) ↦ ec53842_1252_1_2382 (ec53842_1252_1_12207 s) (ec53842_1252_1_13905 s)

@[reducible] noncomputable def ec53842_1252_1_14139 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2369494606444673182552559486000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2369494606444673182552559486000) ec53842_1252_1_2361) :=
  fun (k s : Nat) ↦ ec53842_1252_1_11973 k (ec53842_1252_1_13956 s)

@[reducible] noncomputable def ec53842_1252_1_14140 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2901421967075110019452115606000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2901421967075110019452115606000) ec53842_1252_1_2305) :=
  fun (s : Nat) ↦ ec53842_1252_1_2392 (ec53842_1252_1_12411 s) (ec53842_1252_1_13885 s)

@[reducible] noncomputable def ec53842_1252_1_14142 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 52612451669628661686064993776) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 52612451669628661686064993776) ec53842_1252_1_1130) :=
  fun (k s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 52612451669628661686064993776) ec53842_1252_1_1130 (ec53842_1252_1_11842 k) (ec53842_1252_1_13910 s)

@[reducible] noncomputable def ec53842_1252_1_14153 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (k s : Nat) ↦ ec53842_1252_1_2458 (ec53842_1252_1_14135 k s)

@[reducible] noncomputable def ec53842_1252_1_14158 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4835703278458516699086877600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278458516699086877600) ec53842_1252_1_1486) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4835703278458516699086877600) ec53842_1252_1_1486 (ec53842_1252_1_12209 s) (ec53842_1252_1_13873 s)

@[reducible] noncomputable def ec53842_1252_1_14164 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4835703278458516699086896048) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278458516699086896048) ec53842_1252_1_1361) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4835703278458516699086896048) ec53842_1252_1_1361 (ec53842_1252_1_11852 s) (ec53842_1252_1_13932 s)

@[reducible] noncomputable def ec53842_1252_1_14181 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3600127704648171500445806374896543088) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3600127704648171500445806374896543088) ec53842_1252_1_1882) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3600127704648171500445806374896543088) ec53842_1252_1_1882 (ec53842_1252_1_12207 s) (ec53842_1252_1_13894 s)

@[reducible] noncomputable def ec53842_1252_1_14183 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) ec53842_1252_1_784) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 28) ec53842_1252_1_784 (ec53842_1252_1_11987 s) (ec53842_1252_1_13908 s)

@[reducible] noncomputable def ec53842_1252_1_14187 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2901421967075110019452115606000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2901421967075110019452115606000) ec53842_1252_1_2455) :=
  fun (s : Nat) ↦ ec53842_1252_1_2703 ec53842_1252_1_3009 (ec53842_1252_1_14140 s)

@[reducible] noncomputable def ec53842_1252_1_14188 :
    (ι : Type) → Fintype ι → Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10883591223599295816002223550863929053282304) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10883591223599295816002223550863929053282304) ec53842_1252_1_1372) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (c k s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 10883591223599295816002223550863929053282304) ec53842_1252_1_1372 (ec53842_1252_1_12206 s) (ec53842_1252_1_13906 ι ec_h0 c k)

@[reducible] noncomputable def ec53842_1252_1_14191 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 950737949639244690543631748020317560) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 950737949639244690543631748020317560) ec53842_1252_1_1645) :=
  fun (k s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 950737949639244690543631748020317560) ec53842_1252_1_1645 (ec53842_1252_1_11895 k) (ec53842_1252_1_13957 s)

@[reducible] noncomputable def ec53842_1252_1_14192 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5270916573519783202004673083600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5270916573519783202004673083600) ec53842_1252_1_1457) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5270916573519783202004673083600) ec53842_1252_1_1457 ec53842_1252_1_2813 (ec53842_1252_1_14101 s)

@[reducible] noncomputable def ec53842_1252_1_14194 :
    (ι : Type) → Fintype ι → Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 653336699970331114869681998042718005170274304) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 653336699970331114869681998042718005170274304) ec53842_1252_1_1540) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (c k s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 653336699970331114869681998042718005170274304) ec53842_1252_1_1540 (ec53842_1252_1_12228 s) (ec53842_1252_1_13913 ι ec_h0 c k)

@[reducible] noncomputable def ec53842_1252_1_14195 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4792181948952390048795074340884) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4792181948952390048795074340884) ec53842_1252_1_1541) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4792181948952390048795074340884) ec53842_1252_1_1541 ec53842_1252_1_2813 (ec53842_1252_1_14102 s)

@[reducible] noncomputable def ec53842_1252_1_14202 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2176066475306332514589087402000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2176066475306332514589087402000) ec53842_1252_1_1834) :=
  fun (k s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2176066475306332514589087402000) ec53842_1252_1_1834 (ec53842_1252_1_12169 k) (ec53842_1252_1_13939 k s)

@[reducible] noncomputable def ec53842_1252_1_14203 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2901421967075110019452115606000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2901421967075110019452115606000) ec53842_1252_1_2455) :=
  fun (s : Nat) ↦ ec53842_1252_1_12296 s (ec53842_1252_1_14027 s)

@[reducible] noncomputable def ec53842_1252_1_14204 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 33849922949209616893608014800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 33849922949209616893608014800) ec53842_1252_1_2190) :=
  fun (k s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 33849922949209616893608014800) ec53842_1252_1_2190 (ec53842_1252_1_11895 k) (ec53842_1252_1_14000 s)

@[reducible] noncomputable def ec53842_1252_1_14208 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2535301200335566221169387691409408100) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2535301200335566221169387691409408100) ec53842_1252_1_1981) :=
  fun (s : Nat) ↦ ec53842_1252_1_2327 (ec53842_1252_1_12466 s) (ec53842_1252_1_13938 s)

@[reducible] noncomputable def ec53842_1252_1_14209 :
    Nat → Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 21778071482940056827133360095977692463108) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21778071482940056827133360095977692463108) ec53842_1252_1_2234) :=
  fun (S k d s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 21778071482940056827133360095977692463108) ec53842_1252_1_2234 (ec53842_1252_1_12130 k) (ec53842_1252_1_13929 S k d s)

@[reducible] noncomputable def ec53842_1252_1_14216 :
    Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 316907814353778891874657632272) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 316907814353778891874657632272) ec53842_1252_1_2078) :=
  fun (k d s : Nat) ↦ ec53842_1252_1_2152 (ec53842_1252_1_11842 k) (ec53842_1252_1_14128 k d s)

@[reducible] noncomputable def ec53842_1252_1_14218 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4835703278458516699086877600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278458516699086877600) ec53842_1252_1_2085) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4835703278458516699086877600) ec53842_1252_1_2085 ec53842_1252_1_3009 (ec53842_1252_1_14158 s)

@[reducible] noncomputable def ec53842_1252_1_14219 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20615485181679236) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20615485181679236) ec53842_1252_1_2480) :=
  fun (k s : Nat) ↦ ec53842_1252_1_2624 (ec53842_1252_1_11878 s) (ec53842_1252_1_14123 k s)

@[reducible] noncomputable def ec53842_1252_1_14220 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 144587528025909649302696994808) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 144587528025909649302696994808) ec53842_1252_1_1477) :=
  fun (k s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 144587528025909649302696994808) ec53842_1252_1_1477 (ec53842_1252_1_12169 k) (ec53842_1252_1_13971 k s)

@[reducible] noncomputable def ec53842_1252_1_14223 :
    (ι : Type) → Fintype ι → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10128528054038388995581923219210440) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10128528054038388995581923219210440) ec53842_1252_1_1716) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (c s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 10128528054038388995581923219210440) ec53842_1252_1_1716 (ec53842_1252_1_11804 ι ec_h0 c) (ec53842_1252_1_14074 c s)

@[reducible] noncomputable def ec53842_1252_1_14224 :
    (ι : Type) → Fintype ι → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 126752383275035493939602143762186440) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 126752383275035493939602143762186440) ec53842_1252_1_1637) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (c s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 126752383275035493939602143762186440) ec53842_1252_1_1637 (ec53842_1252_1_11804 ι ec_h0 c) (ec53842_1252_1_14057 c s)

@[reducible] noncomputable def ec53842_1252_1_14226 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7229376401295482465134849740800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7229376401295482465134849740800) ec53842_1252_1_2090) :=
  fun (k s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7229376401295482465134849740800) ec53842_1252_1_2090 (ec53842_1252_1_12169 k) (ec53842_1252_1_13996 k s)

@[reducible] noncomputable def ec53842_1252_1_14227 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1208925819614629174771724000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1208925819614629174771724000) ec53842_1252_1_1945) :=
  fun (k s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1208925819614629174771724000) ec53842_1252_1_1945 (ec53842_1252_1_12169 k) (ec53842_1252_1_13967 k s)

@[reducible] noncomputable def ec53842_1252_1_14228 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4835703278458516699086880) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278458516699086880) ec53842_1252_1_1553) :=
  fun (k d : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4835703278458516699086880) ec53842_1252_1_1553 (ec53842_1252_1_12446 d) (ec53842_1252_1_13909 k d)

@[reducible] noncomputable def ec53842_1252_1_14229 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 483570327845851669908689606400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 483570327845851669908689606400) ec53842_1252_1_1161) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 483570327845851669908689606400) ec53842_1252_1_1161 (ec53842_1252_1_12247 s) (ec53842_1252_1_13926 s)

@[reducible] noncomputable def ec53842_1252_1_14231 :
    (ι : Type) → Fintype ι → Nat → Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5444517870734991237192767348376622333972) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5444517870734991237192767348376622333972) ec53842_1252_1_1873) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5444517870734991237192767348376622333972) ec53842_1252_1_1873 (ec53842_1252_1_12376 k d) (ec53842_1252_1_13911 ι ec_h0 C c d)

@[reducible] noncomputable def ec53842_1252_1_14239 :
    Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6247538564456075083043115016763868285252403200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6247538564456075083043115016763868285252403200) ec53842_1252_1_1857) :=
  fun (c k s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6247538564456075083043115016763868285252403200) ec53842_1252_1_1857 (ec53842_1252_1_11895 k) (ec53842_1252_1_14047 c s)

@[reducible] noncomputable def ec53842_1252_1_14243 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (k s : Nat) ↦ ec53842_1252_1_2768 (ec53842_1252_1_14219 k s)

@[reducible] noncomputable def ec53842_1252_1_14246 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2535301200335566221169387691409408100) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2535301200335566221169387691409408100) ec53842_1252_1_2280) :=
  fun (s : Nat) ↦ ec53842_1252_1_2382 ec53842_1252_1_3009 (ec53842_1252_1_14208 s)

@[reducible] noncomputable def ec53842_1252_1_14247 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 26596368031521841844977711600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26596368031521841844977711600) ec53842_1252_1_1896) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 26596368031521841844977711600) ec53842_1252_1_1896 (ec53842_1252_1_12297 s) (ec53842_1252_1_13984 s)

@[reducible] noncomputable def ec53842_1252_1_14248 :
    (ι : Type) → Fintype ι → Nat → Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2140871539058939821703489597506278540679053312) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2140871539058939821703489597506278540679053312) ec53842_1252_1_2170) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2140871539058939821703489597506278540679053312) ec53842_1252_1_2170 (ec53842_1252_1_12351 k d) (ec53842_1252_1_13923 ι ec_h0 C c k)

@[reducible] noncomputable def ec53842_1252_1_14252 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2535301200335566221169387691409408100) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2535301200335566221169387691409408100) ec53842_1252_1_2393) :=
  fun (k s : Nat) ↦ ec53842_1252_1_2702 (ec53842_1252_1_11895 k) (ec53842_1252_1_14138 s)

@[reducible] noncomputable def ec53842_1252_1_14254 :
    (ι : Type) → Fintype ι → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 332306998941393264965510945419558916) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 332306998941393264965510945419558916) ec53842_1252_1_1618) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 332306998941393264965510945419558916) ec53842_1252_1_1618 (ec53842_1252_1_11760 ι ec_h0) (ec53842_1252_1_14125 ι ec_h0 d)

@[reducible] noncomputable def ec53842_1252_1_14255 :
    Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 190658605344196358897279427811492541235300) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 190658605344196358897279427811492541235300) ec53842_1252_1_1833) :=
  fun (c k s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 190658605344196358897279427811492541235300) ec53842_1252_1_1833 (ec53842_1252_1_12169 k) (ec53842_1252_1_14016 c k s)

@[reducible] noncomputable def ec53842_1252_1_14256 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2901421967075110019452115606000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2901421967075110019452115606000) ec53842_1252_1_2455) :=
  fun (s : Nat) ↦ ec53842_1252_1_12296 s (ec53842_1252_1_14108 s)

@[reducible] noncomputable def ec53842_1252_1_14259 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2369494606444673182552559486000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2369494606444673182552559486000) ec53842_1252_1_2584) :=
  fun (k s : Nat) ↦ ec53842_1252_1_2836 (ec53842_1252_1_12169 k) (ec53842_1252_1_14127 k s)

@[reducible] noncomputable def ec53842_1252_1_14260 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3310089766545638466850400064921246918579400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3310089766545638466850400064921246918579400) ec53842_1252_1_2478) :=
  fun (k s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3310089766545638466850400064921246918579400) ec53842_1252_1_2478 (ec53842_1252_1_11878 s) (ec53842_1252_1_14129 k s)

@[reducible] noncomputable def ec53842_1252_1_14261 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) ec53842_1252_1_1533) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24) ec53842_1252_1_1533 (ec53842_1252_1_12308 s) (ec53842_1252_1_14014 s)

@[reducible] noncomputable def ec53842_1252_1_14270 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4835703278458516699086896028) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278458516699086896028) ec53842_1252_1_1745) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4835703278458516699086896028) ec53842_1252_1_1745 (ec53842_1252_1_12200 s) (ec53842_1252_1_14049 s)

@[reducible] noncomputable def ec53842_1252_1_14273 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2901421967075110019452115606000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2901421967075110019452115606000) ec53842_1252_1_2595) :=
  fun (k s : Nat) ↦ ec53842_1252_1_12037 k (ec53842_1252_1_14187 s)

@[reducible] noncomputable def ec53842_1252_1_14274 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (k s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7229376401295482465134849740800) ec53842_1252_1_2181 (ec53842_1252_1_14226 k s)

@[reducible] noncomputable def ec53842_1252_1_14282 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (k s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 144587528025909649302696994808) ec53842_1252_1_1947 (ec53842_1252_1_14220 k s)

@[reducible] noncomputable def ec53842_1252_1_14283 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (k d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4835703278458516699086880) ec53842_1252_1_2070 (ec53842_1252_1_14228 k d)

@[reducible] noncomputable def ec53842_1252_1_14291 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (k s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1208925819614629174771724000) ec53842_1252_1_2312 (ec53842_1252_1_14227 k s)

@[reducible] noncomputable def ec53842_1252_1_14294 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2535301200335566221169387691409408100) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2535301200335566221169387691409408100) ec53842_1252_1_2393) :=
  fun (s : Nat) ↦ ec53842_1252_1_2702 ec53842_1252_1_5881 (ec53842_1252_1_14246 s)

@[reducible] noncomputable def ec53842_1252_1_14320 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2901421967075110019452115606000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2901421967075110019452115606000) ec53842_1252_1_2595) :=
  fun (k s : Nat) ↦ ec53842_1252_1_12037 k (ec53842_1252_1_14203 s)

@[reducible] noncomputable def ec53842_1252_1_14325 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3600127704648171500445806374896543088) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3600127704648171500445806374896543088) ec53842_1252_1_2163) :=
  fun (k s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3600127704648171500445806374896543088) ec53842_1252_1_2163 (ec53842_1252_1_11895 k) (ec53842_1252_1_14181 s)

@[reducible] noncomputable def ec53842_1252_1_14327 :
    (ι : Type) → Fintype ι → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 126752383275035493939602143762186440) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 126752383275035493939602143762186440) ec53842_1252_1_1887) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (c s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 126752383275035493939602143762186440) ec53842_1252_1_1887 ec53842_1252_1_3009 (ec53842_1252_1_14224 ι ec_h0 c s)

@[reducible] noncomputable def ec53842_1252_1_14333 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2535301200335566221169387690360832100) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2535301200335566221169387690360832100) ec53842_1252_1_1608) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2535301200335566221169387690360832100) ec53842_1252_1_1608 (ec53842_1252_1_12466 s) (ec53842_1252_1_14075 s)

@[reducible] noncomputable def ec53842_1252_1_14335 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2535301200335566221169387690465689700) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2535301200335566221169387690465689700) ec53842_1252_1_1656) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2535301200335566221169387690465689700) ec53842_1252_1_1656 (ec53842_1252_1_12466 s) (ec53842_1252_1_14061 s)

@[reducible] noncomputable def ec53842_1252_1_14351 :
    (ι : Type) → Fintype ι → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10128528054038388995581923219210440) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10128528054038388995581923219210440) ec53842_1252_1_2047) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (c s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 10128528054038388995581923219210440) ec53842_1252_1_2047 ec53842_1252_1_3009 (ec53842_1252_1_14223 ι ec_h0 c s)

@[reducible] noncomputable def ec53842_1252_1_14352 :
    (ι : Type) → Fintype ι → Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 653336699970331114869681998042718005170274304) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 653336699970331114869681998042718005170274304) ec53842_1252_1_1998) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (c k s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 653336699970331114869681998042718005170274304) ec53842_1252_1_1998 (ec53842_1252_1_11878 s) (ec53842_1252_1_14194 ι ec_h0 c k s)

@[reducible] noncomputable def ec53842_1252_1_14361 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 52612451669628661686064993776) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 52612451669628661686064993776) ec53842_1252_1_1574) :=
  fun (k s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 52612451669628661686064993776) ec53842_1252_1_1574 (ec53842_1252_1_12200 s) (ec53842_1252_1_14142 k s)

@[reducible] noncomputable def ec53842_1252_1_14367 :
    (ι : Type) → Fintype ι → Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10883591223599295816002223550863929053282304) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10883591223599295816002223550863929053282304) ec53842_1252_1_2064) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (c k s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 10883591223599295816002223550863929053282304) ec53842_1252_1_2064 (ec53842_1252_1_11878 s) (ec53842_1252_1_14188 ι ec_h0 c k s)

@[reducible] noncomputable def ec53842_1252_1_14374 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2369494606444673182552559486000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2369494606444673182552559486000) ec53842_1252_1_2584) :=
  fun (k s : Nat) ↦ ec53842_1252_1_2836 (ec53842_1252_1_12412 s) (ec53842_1252_1_14139 k s)

@[reducible] noncomputable def ec53842_1252_1_14385 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 24) ec53842_1252_1_1905 (ec53842_1252_1_14261 s)

@[reducible] noncomputable def ec53842_1252_1_14397 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4835703278458516699086896048) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278458516699086896048) ec53842_1252_1_1912) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4835703278458516699086896048) ec53842_1252_1_1912 (ec53842_1252_1_12138 s) (ec53842_1252_1_14164 s)

@[reducible] noncomputable def ec53842_1252_1_14418 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2901421967075110019452115606000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2901421967075110019452115606000) ec53842_1252_1_2595) :=
  fun (k s : Nat) ↦ ec53842_1252_1_12037 k (ec53842_1252_1_14256 s)

@[reducible] noncomputable def ec53842_1252_1_14432 :
    (ι : Type) → Fintype ι → Nat → Nat → Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5444517870734991237192767348376622333972) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5444517870734991237192767348376622333972) ec53842_1252_1_2151) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5444517870734991237192767348376622333972) ec53842_1252_1_2151 (ec53842_1252_1_11852 s) (ec53842_1252_1_14231 ι ec_h0 C c k d)

@[reducible] noncomputable def ec53842_1252_1_14434 :
    Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 316907814353778891874657632272) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 316907814353778891874657632272) ec53842_1252_1_2133) :=
  fun (k d s : Nat) ↦ ec53842_1252_1_2378 (ec53842_1252_1_12130 k) (ec53842_1252_1_14216 k d s)

@[reducible] noncomputable def ec53842_1252_1_14451 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 950737949639244690543631748020317560) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 950737949639244690543631748020317560) ec53842_1252_1_1889) :=
  fun (k s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 950737949639244690543631748020317560) ec53842_1252_1_1889 (ec53842_1252_1_12169 k) (ec53842_1252_1_14191 k s)

@[reducible] noncomputable def ec53842_1252_1_14455 :
    Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6247538564456075083043115016763868285252403200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6247538564456075083043115016763868285252403200) ec53842_1252_1_2182) :=
  fun (c k s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6247538564456075083043115016763868285252403200) ec53842_1252_1_2182 (ec53842_1252_1_11868 s) (ec53842_1252_1_14239 c k s)

@[reducible] noncomputable def ec53842_1252_1_14456 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 26596368031521841844977711600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26596368031521841844977711600) ec53842_1252_1_2238) :=
  fun (k s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 26596368031521841844977711600) ec53842_1252_1_2238 (ec53842_1252_1_11895 k) (ec53842_1252_1_14247 s)

@[reducible] noncomputable def ec53842_1252_1_14459 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) ec53842_1252_1_1293) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 28) ec53842_1252_1_1293 (ec53842_1252_1_12374 s) (ec53842_1252_1_14183 s)

@[reducible] noncomputable def ec53842_1252_1_14460 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 33849922949209616893608014800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 33849922949209616893608014800) ec53842_1252_1_2423) :=
  fun (k s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 33849922949209616893608014800) ec53842_1252_1_2423 (ec53842_1252_1_12169 k) (ec53842_1252_1_14204 k s)

@[reducible] noncomputable def ec53842_1252_1_14461 :
    Nat → Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 21778071482940056827133360095977692463108) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21778071482940056827133360095977692463108) ec53842_1252_1_2437) :=
  fun (S k d s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 21778071482940056827133360095977692463108) ec53842_1252_1_2437 (ec53842_1252_1_12116 k d) (ec53842_1252_1_14209 S k d s)

@[reducible] noncomputable def ec53842_1252_1_14463 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2535301200335566221169387691409408100) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2535301200335566221169387691409408100) ec53842_1252_1_2569) :=
  fun (k s : Nat) ↦ ec53842_1252_1_2810 (ec53842_1252_1_12169 k) (ec53842_1252_1_14252 k s)

@[reducible] noncomputable def ec53842_1252_1_14464 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2535301200335566221169387691409408100) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2535301200335566221169387691409408100) ec53842_1252_1_2569) :=
  fun (k s : Nat) ↦ ec53842_1252_1_2810 (ec53842_1252_1_11895 k) (ec53842_1252_1_14294 s)

@[reducible] noncomputable def ec53842_1252_1_14472 :
    (ι : Type) → Fintype ι → Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 332306998941393264965510945419558916) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 332306998941393264965510945419558916) ec53842_1252_1_2093) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 332306998941393264965510945419558916) ec53842_1252_1_2093 (ec53842_1252_1_12009 ι ec_h0 C c) (ec53842_1252_1_14254 ι ec_h0 d)

@[reducible] noncomputable def ec53842_1252_1_14474 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4835703278458516699086896028) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278458516699086896028) ec53842_1252_1_1852) :=
  fun (k s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4835703278458516699086896028) ec53842_1252_1_1852 (ec53842_1252_1_11842 k) (ec53842_1252_1_14270 s)

@[reducible] noncomputable def ec53842_1252_1_14476 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4792181948952390048795074340884) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4792181948952390048795074340884) ec53842_1252_1_1974) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4792181948952390048795074340884) ec53842_1252_1_1974 (ec53842_1252_1_12466 s) (ec53842_1252_1_14195 s)

@[reducible] noncomputable def ec53842_1252_1_14477 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5270916573519783202004673083600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5270916573519783202004673083600) ec53842_1252_1_2000) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5270916573519783202004673083600) ec53842_1252_1_2000 (ec53842_1252_1_12411 s) (ec53842_1252_1_14192 s)

@[reducible] noncomputable def ec53842_1252_1_14480 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2176066475306332514589087402000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2176066475306332514589087402000) ec53842_1252_1_2308) :=
  fun (k s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2176066475306332514589087402000) ec53842_1252_1_2308 (ec53842_1252_1_12299 s) (ec53842_1252_1_14202 k s)

@[reducible] noncomputable def ec53842_1252_1_14483 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2369494606444673182552559486000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2369494606444673182552559486000) ec53842_1252_1_2882) :=
  fun (k s : Nat) ↦ ec53842_1252_1_3032 (ec53842_1252_1_12317 s) (ec53842_1252_1_14259 k s)

@[reducible] noncomputable def ec53842_1252_1_14484 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4835703278458516699086877600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278458516699086877600) ec53842_1252_1_2338) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4835703278458516699086877600) ec53842_1252_1_2338 (ec53842_1252_1_12297 s) (ec53842_1252_1_14218 s)

@[reducible] noncomputable def ec53842_1252_1_14487 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2901421967075110019452115606000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2901421967075110019452115606000) ec53842_1252_1_2809) :=
  fun (k s : Nat) ↦ ec53842_1252_1_12305 k (ec53842_1252_1_14273 k s)

@[reducible] noncomputable def ec53842_1252_1_14493 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (k s : Nat) ↦ ec53842_1252_1_3360 (ec53842_1252_1_14487 k s)

@[reducible] noncomputable def ec53842_1252_1_14496 :
    (ι : Type) → Fintype ι → Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10128528054038388995581923219210440) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10128528054038388995581923219210440) ec53842_1252_1_2301) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (c k s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 10128528054038388995581923219210440) ec53842_1252_1_2301 (ec53842_1252_1_11895 k) (ec53842_1252_1_14351 ι ec_h0 c s)

@[reducible] noncomputable def ec53842_1252_1_14501 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (k s : Nat) ↦ ec53842_1252_1_3185 (ec53842_1252_1_14483 k s)

@[reducible] noncomputable def ec53842_1252_1_14502 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2901421967075110019452115606000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2901421967075110019452115606000) ec53842_1252_1_2809) :=
  fun (k s : Nat) ↦ ec53842_1252_1_12305 k (ec53842_1252_1_14320 k s)

@[reducible] noncomputable def ec53842_1252_1_14509 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 483570327845851669908689606400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 483570327845851669908689606400) ec53842_1252_1_1717) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 483570327845851669908689606400) ec53842_1252_1_1717 (ec53842_1252_1_12466 s) (ec53842_1252_1_14229 s)

@[reducible] noncomputable def ec53842_1252_1_14519 :
    (ι : Type) → Fintype ι → Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 126752383275035493939602143762186440) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 126752383275035493939602143762186440) ec53842_1252_1_2290) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (c k s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 126752383275035493939602143762186440) ec53842_1252_1_2290 (ec53842_1252_1_11895 k) (ec53842_1252_1_14327 ι ec_h0 c s)

@[reducible] noncomputable def ec53842_1252_1_14527 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (k s : Nat) ↦ ec53842_1252_1_3360 (ec53842_1252_1_14502 k s)

@[reducible] noncomputable def ec53842_1252_1_14536 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2369494606444673182552559486000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2369494606444673182552559486000) ec53842_1252_1_2882) :=
  fun (k s : Nat) ↦ ec53842_1252_1_3032 (ec53842_1252_1_12169 k) (ec53842_1252_1_14374 k s)

@[reducible] noncomputable def ec53842_1252_1_14545 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3310089766545638466850400064921246918579400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3310089766545638466850400064921246918579400) ec53842_1252_1_2619) :=
  fun (k s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3310089766545638466850400064921246918579400) ec53842_1252_1_2619 (ec53842_1252_1_12320 s) (ec53842_1252_1_14260 k s)

@[reducible] noncomputable def ec53842_1252_1_14547 :
    (ι : Type) → Fintype ι → Nat → Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2140871539058939821703489597506278540679053312) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2140871539058939821703489597506278540679053312) ec53842_1252_1_2546) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2140871539058939821703489597506278540679053312) ec53842_1252_1_2546 (ec53842_1252_1_12481 k d) (ec53842_1252_1_14248 ι ec_h0 C c k d)

@[reducible] noncomputable def ec53842_1252_1_14553 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (k s : Nat) ↦ ec53842_1252_1_3185 (ec53842_1252_1_14536 k s)

@[reducible] noncomputable def ec53842_1252_1_14557 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2901421967075110019452115606000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2901421967075110019452115606000) ec53842_1252_1_2809) :=
  fun (k s : Nat) ↦ ec53842_1252_1_12305 k (ec53842_1252_1_14418 k s)

@[reducible] noncomputable def ec53842_1252_1_14563 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4792181948952390048795074340884) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4792181948952390048795074340884) ec53842_1252_1_2149) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4792181948952390048795074340884) ec53842_1252_1_2149 ec53842_1252_1_3009 (ec53842_1252_1_14476 s)

@[reducible] noncomputable def ec53842_1252_1_14577 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5270916573519783202004673083600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5270916573519783202004673083600) ec53842_1252_1_2249) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5270916573519783202004673083600) ec53842_1252_1_2249 ec53842_1252_1_3009 (ec53842_1252_1_14477 s)

@[reducible] noncomputable def ec53842_1252_1_14578 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4835703278458516699086896048) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278458516699086896048) ec53842_1252_1_2261) :=
  fun (k s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4835703278458516699086896048) ec53842_1252_1_2261 (ec53842_1252_1_11842 k) (ec53842_1252_1_14397 s)

@[reducible] noncomputable def ec53842_1252_1_14580 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3600127704648171500445806374896543088) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3600127704648171500445806374896543088) ec53842_1252_1_2466) :=
  fun (k s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3600127704648171500445806374896543088) ec53842_1252_1_2466 (ec53842_1252_1_12169 k) (ec53842_1252_1_14325 k s)

@[reducible] noncomputable def ec53842_1252_1_14583 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2535301200335566221169387690360832100) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2535301200335566221169387690360832100) ec53842_1252_1_2043) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2535301200335566221169387690360832100) ec53842_1252_1_2043 (ec53842_1252_1_12247 s) (ec53842_1252_1_14333 s)

@[reducible] noncomputable def ec53842_1252_1_14588 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2535301200335566221169387690465689700) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2535301200335566221169387690465689700) ec53842_1252_1_1999) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2535301200335566221169387690465689700) ec53842_1252_1_1999 (ec53842_1252_1_12247 s) (ec53842_1252_1_14335 s)

@[reducible] noncomputable def ec53842_1252_1_14595 :
    (ι : Type) → Fintype ι → Nat → Nat → Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5444517870734991237192767348376622333972) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5444517870734991237192767348376622333972) ec53842_1252_1_2508) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5444517870734991237192767348376622333972) ec53842_1252_1_2508 (ec53842_1252_1_11842 k) (ec53842_1252_1_14432 ι ec_h0 C c k d s)

@[reducible] noncomputable def ec53842_1252_1_14597 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 52612451669628661686064993776) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 52612451669628661686064993776) ec53842_1252_1_1881) :=
  fun (k s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 52612451669628661686064993776) ec53842_1252_1_1881 (ec53842_1252_1_12130 k) (ec53842_1252_1_14361 k s)

@[reducible] noncomputable def ec53842_1252_1_14606 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (k s : Nat) ↦ ec53842_1252_1_3360 (ec53842_1252_1_14557 k s)

@[reducible] noncomputable def ec53842_1252_1_14610 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 483570327845851669908689606400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 483570327845851669908689606400) ec53842_1252_1_2067) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 483570327845851669908689606400) ec53842_1252_1_2067 ec53842_1252_1_2813 (ec53842_1252_1_14509 s)

@[reducible] noncomputable def ec53842_1252_1_14616 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2535301200335566221169387691409408100) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2535301200335566221169387691409408100) ec53842_1252_1_2816) :=
  fun (k s : Nat) ↦ ec53842_1252_1_3033 (ec53842_1252_1_12169 k) (ec53842_1252_1_14464 k s)

@[reducible] noncomputable def ec53842_1252_1_14621 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2535301200335566221169387691409408100) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2535301200335566221169387691409408100) ec53842_1252_1_2816) :=
  fun (k s : Nat) ↦ ec53842_1252_1_3033 (ec53842_1252_1_12175 s) (ec53842_1252_1_14463 k s)

@[reducible] noncomputable def ec53842_1252_1_14632 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (k s : Nat) ↦ ec53842_1252_1_3164 (ec53842_1252_1_14616 k s)

@[reducible] noncomputable def ec53842_1252_1_14637 :
    Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 316907814353778891874657632272) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 316907814353778891874657632272) ec53842_1252_1_2422) :=
  fun (k d s : Nat) ↦ ec53842_1252_1_2657 (ec53842_1252_1_12351 k d) (ec53842_1252_1_14434 k d s)

@[reducible] noncomputable def ec53842_1252_1_14642 :
    Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6247538564456075083043115016763868285252403200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6247538564456075083043115016763868285252403200) ec53842_1252_1_2535) :=
  fun (c k s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6247538564456075083043115016763868285252403200) ec53842_1252_1_2535 (ec53842_1252_1_12169 k) (ec53842_1252_1_14455 c k s)

@[reducible] noncomputable def ec53842_1252_1_14644 :
    (ι : Type) → Fintype ι → Nat → Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 332306998941393264965510945419558916) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 332306998941393264965510945419558916) ec53842_1252_1_2276) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 332306998941393264965510945419558916) ec53842_1252_1_2276 (ec53842_1252_1_11842 k) (ec53842_1252_1_14472 ι ec_h0 C c d)

@[reducible] noncomputable def ec53842_1252_1_14648 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (k s : Nat) ↦ ec53842_1252_1_3164 (ec53842_1252_1_14621 k s)

@[reducible] noncomputable def ec53842_1252_1_14659 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4835703278458516699086877600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278458516699086877600) ec53842_1252_1_2468) :=
  fun (k s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4835703278458516699086877600) ec53842_1252_1_2468 (ec53842_1252_1_11895 k) (ec53842_1252_1_14484 s)

@[reducible] noncomputable def ec53842_1252_1_14664 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 26596368031521841844977711600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26596368031521841844977711600) ec53842_1252_1_2403) :=
  fun (k s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 26596368031521841844977711600) ec53842_1252_1_2403 (ec53842_1252_1_12156 s) (ec53842_1252_1_14456 k s)

@[reducible] noncomputable def ec53842_1252_1_14677 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) ec53842_1252_1_1561) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 28) ec53842_1252_1_1561 (ec53842_1252_1_12277 s) (ec53842_1252_1_14459 s)

@[reducible] noncomputable def ec53842_1252_1_14680 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4835703278458516699086896028) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278458516699086896028) ec53842_1252_1_2295) :=
  fun (k s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4835703278458516699086896028) ec53842_1252_1_2295 (ec53842_1252_1_12130 k) (ec53842_1252_1_14474 k s)

@[reducible] noncomputable def ec53842_1252_1_14682 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2535301200335566221169387690465689700) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2535301200335566221169387690465689700) ec53842_1252_1_2222) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2535301200335566221169387690465689700) ec53842_1252_1_2222 ec53842_1252_1_4813 (ec53842_1252_1_14588 s)

@[reducible] noncomputable def ec53842_1252_1_14683 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2535301200335566221169387690360832100) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2535301200335566221169387690360832100) ec53842_1252_1_2270) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2535301200335566221169387690360832100) ec53842_1252_1_2270 ec53842_1252_1_4813 (ec53842_1252_1_14583 s)

@[reducible] noncomputable def ec53842_1252_1_14685 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 33849922949209616893608014800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 33849922949209616893608014800) ec53842_1252_1_2678) :=
  fun (k s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 33849922949209616893608014800) ec53842_1252_1_2678 (ec53842_1252_1_12297 s) (ec53842_1252_1_14460 k s)

@[reducible] noncomputable def ec53842_1252_1_14690 :
    (ι : Type) → Fintype ι → Nat → Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2140871539058939821703489597506278540679053312) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2140871539058939821703489597506278540679053312) ec53842_1252_1_2627) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2140871539058939821703489597506278540679053312) ec53842_1252_1_2627 (ec53842_1252_1_11760 ι ec_h0) (ec53842_1252_1_14547 ι ec_h0 C c k d)

@[reducible] noncomputable def ec53842_1252_1_14694 :
    (ι : Type) → Fintype ι → Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 653336699970331114869681998042718005170274304) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 653336699970331114869681998042718005170274304) ec53842_1252_1_2164) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (c k s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 653336699970331114869681998042718005170274304) ec53842_1252_1_2164 (ec53842_1252_1_12750 ι ec_h0 c s) (ec53842_1252_1_14352 ι ec_h0 c k s)

@[reducible] noncomputable def ec53842_1252_1_14695 :
    (ι : Type) → Fintype ι → Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10883591223599295816002223550863929053282304) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10883591223599295816002223550863929053282304) ec53842_1252_1_2306) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (c k s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 10883591223599295816002223550863929053282304) ec53842_1252_1_2306 (ec53842_1252_1_12756 ι ec_h0 c s) (ec53842_1252_1_14367 ι ec_h0 c k s)

@[reducible] noncomputable def ec53842_1252_1_14698 :
    Nat → Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 21778071482940056827133360095977692463108) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21778071482940056827133360095977692463108) ec53842_1252_1_2607) :=
  fun (S k d s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 21778071482940056827133360095977692463108) ec53842_1252_1_2607 (ec53842_1252_1_12351 k d) (ec53842_1252_1_14461 S k d s)

@[reducible] noncomputable def ec53842_1252_1_14700 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3310089766545638466850400064921246918579400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3310089766545638466850400064921246918579400) ec53842_1252_1_2754) :=
  fun (k s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3310089766545638466850400064921246918579400) ec53842_1252_1_2754 (ec53842_1252_1_11886 s) (ec53842_1252_1_14545 k s)

@[reducible] noncomputable def ec53842_1252_1_14704 :
    (ι : Type) → Fintype ι → Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 126752383275035493939602143762186440) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 126752383275035493939602143762186440) ec53842_1252_1_2364) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (c k s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 126752383275035493939602143762186440) ec53842_1252_1_2364 (ec53842_1252_1_12169 k) (ec53842_1252_1_14519 ι ec_h0 c k s)

@[reducible] noncomputable def ec53842_1252_1_14705 :
    (ι : Type) → Fintype ι → Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10128528054038388995581923219210440) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10128528054038388995581923219210440) ec53842_1252_1_2485) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (c k s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 10128528054038388995581923219210440) ec53842_1252_1_2485 (ec53842_1252_1_12169 k) (ec53842_1252_1_14496 ι ec_h0 c k s)

@[reducible] noncomputable def ec53842_1252_1_14707 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4792181948952390048795074340884) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4792181948952390048795074340884) ec53842_1252_1_2415) :=
  fun (k s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4792181948952390048795074340884) ec53842_1252_1_2415 (ec53842_1252_1_11895 k) (ec53842_1252_1_14563 s)

@[reducible] noncomputable def ec53842_1252_1_14723 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5270916573519783202004673083600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5270916573519783202004673083600) ec53842_1252_1_2465) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5270916573519783202004673083600) ec53842_1252_1_2465 (ec53842_1252_1_12209 s) (ec53842_1252_1_14577 s)

@[reducible] noncomputable def ec53842_1252_1_14725 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4835703278458516699086896048) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278458516699086896048) ec53842_1252_1_2464) :=
  fun (k s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4835703278458516699086896048) ec53842_1252_1_2464 (ec53842_1252_1_12130 k) (ec53842_1252_1_14578 k s)

@[reducible] noncomputable def ec53842_1252_1_14727 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2535301200335566221169387690360832100) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2535301200335566221169387690360832100) ec53842_1252_1_2366) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2535301200335566221169387690360832100) ec53842_1252_1_2366 ec53842_1252_1_3009 (ec53842_1252_1_14683 s)

@[reducible] noncomputable def ec53842_1252_1_14728 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2535301200335566221169387690465689700) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2535301200335566221169387690465689700) ec53842_1252_1_2434) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2535301200335566221169387690465689700) ec53842_1252_1_2434 ec53842_1252_1_3009 (ec53842_1252_1_14682 s)

@[reducible] noncomputable def ec53842_1252_1_14731 :
    (ι : Type) → Fintype ι → Nat → Nat → Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5444517870734991237192767348376622333972) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5444517870734991237192767348376622333972) ec53842_1252_1_2675) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5444517870734991237192767348376622333972) ec53842_1252_1_2675 (ec53842_1252_1_12130 k) (ec53842_1252_1_14595 ι ec_h0 C c k d s)

@[reducible] noncomputable def ec53842_1252_1_14732 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3600127704648171500445806374896543088) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3600127704648171500445806374896543088) ec53842_1252_1_2679) :=
  fun (k s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3600127704648171500445806374896543088) ec53842_1252_1_2679 (ec53842_1252_1_12247 s) (ec53842_1252_1_14580 k s)

@[reducible] noncomputable def ec53842_1252_1_14733 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 52612451669628661686064993776) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 52612451669628661686064993776) ec53842_1252_1_2233) :=
  fun (k s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 52612451669628661686064993776) ec53842_1252_1_2233 (ec53842_1252_1_12221 s) (ec53842_1252_1_14597 k s)

@[reducible] noncomputable def ec53842_1252_1_14742 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) ec53842_1252_1_1986) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 28) ec53842_1252_1_1986 (ec53842_1252_1_11845 s) (ec53842_1252_1_14677 s)

@[reducible] noncomputable def ec53842_1252_1_14745 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (k s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4835703278458516699086896048) ec53842_1252_1_2722 (ec53842_1252_1_14725 k s)

@[reducible] noncomputable def ec53842_1252_1_14748 :
    (ι : Type) → Fintype ι → Nat → Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 332306998941393264965510945419558916) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 332306998941393264965510945419558916) ec53842_1252_1_2400) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 332306998941393264965510945419558916) ec53842_1252_1_2400 (ec53842_1252_1_12130 k) (ec53842_1252_1_14644 ι ec_h0 C c k d)

@[reducible] noncomputable def ec53842_1252_1_14750 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 33849922949209616893608014800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 33849922949209616893608014800) ec53842_1252_1_2776) :=
  fun (k s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 33849922949209616893608014800) ec53842_1252_1_2776 (ec53842_1252_1_11878 s) (ec53842_1252_1_14685 k s)

@[reducible] noncomputable def ec53842_1252_1_14751 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4835703278458516699086877600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278458516699086877600) ec53842_1252_1_2630) :=
  fun (k s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4835703278458516699086877600) ec53842_1252_1_2630 (ec53842_1252_1_12169 k) (ec53842_1252_1_14659 k s)

@[reducible] noncomputable def ec53842_1252_1_14755 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 483570327845851669908689606400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 483570327845851669908689606400) ec53842_1252_1_2226) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 483570327845851669908689606400) ec53842_1252_1_2226 (ec53842_1252_1_12411 s) (ec53842_1252_1_14610 s)

@[reducible] noncomputable def ec53842_1252_1_14760 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (k s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 52612451669628661686064993776) ec53842_1252_1_2516 (ec53842_1252_1_14733 k s)

@[reducible] noncomputable def ec53842_1252_1_14761 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 26596368031521841844977711600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26596368031521841844977711600) ec53842_1252_1_2641) :=
  fun (k s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 26596368031521841844977711600) ec53842_1252_1_2641 (ec53842_1252_1_12169 k) (ec53842_1252_1_14664 k s)

@[reducible] noncomputable def ec53842_1252_1_14768 :
    Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 316907814353778891874657632272) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 316907814353778891874657632272) ec53842_1252_1_2579) :=
  fun (k d s : Nat) ↦ ec53842_1252_1_2854 (ec53842_1252_1_12481 k d) (ec53842_1252_1_14637 k d s)

@[reducible] noncomputable def ec53842_1252_1_14777 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4835703278458516699086896028) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278458516699086896028) ec53842_1252_1_2388) :=
  fun (k s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4835703278458516699086896028) ec53842_1252_1_2388 (ec53842_1252_1_12199 s) (ec53842_1252_1_14680 k s)

@[reducible] noncomputable def ec53842_1252_1_14783 :
    Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (k d s : Nat) ↦ ec53842_1252_1_2954 (ec53842_1252_1_14768 k d s)

@[reducible] noncomputable def ec53842_1252_1_14792 :
    Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6247538564456075083043115016763868285252403200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6247538564456075083043115016763868285252403200) ec53842_1252_1_2589) :=
  fun (c k s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6247538564456075083043115016763868285252403200) ec53842_1252_1_2589 (ec53842_1252_1_12414 k) (ec53842_1252_1_14642 c k s)

@[reducible] noncomputable def ec53842_1252_1_14797 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 28) ec53842_1252_1_2154 (ec53842_1252_1_14742 s)

@[reducible] noncomputable def ec53842_1252_1_14819 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (k s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 33849922949209616893608014800) ec53842_1252_1_3005 (ec53842_1252_1_14750 k s)

@[reducible] noncomputable def ec53842_1252_1_14828 :
    (ι : Type) → Fintype ι → Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10128528054038388995581923219210440) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10128528054038388995581923219210440) ec53842_1252_1_2665) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (c k s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 10128528054038388995581923219210440) ec53842_1252_1_2665 (ec53842_1252_1_12086 s) (ec53842_1252_1_14705 ι ec_h0 c k s)

@[reducible] noncomputable def ec53842_1252_1_14830 :
    (ι : Type) → Fintype ι → Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 126752383275035493939602143762186440) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 126752383275035493939602143762186440) ec53842_1252_1_2617) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (c k s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 126752383275035493939602143762186440) ec53842_1252_1_2617 (ec53842_1252_1_12082 s) (ec53842_1252_1_14704 ι ec_h0 c k s)

@[reducible] noncomputable def ec53842_1252_1_14831 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5270916573519783202004673083600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5270916573519783202004673083600) ec53842_1252_1_2625) :=
  fun (k s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5270916573519783202004673083600) ec53842_1252_1_2625 (ec53842_1252_1_11895 k) (ec53842_1252_1_14723 s)

@[reducible] noncomputable def ec53842_1252_1_14841 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2535301200335566221169387690360832100) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2535301200335566221169387690360832100) ec53842_1252_1_2646) :=
  fun (k s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2535301200335566221169387690360832100) ec53842_1252_1_2646 (ec53842_1252_1_11895 k) (ec53842_1252_1_14727 s)

@[reducible] noncomputable def ec53842_1252_1_14848 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2535301200335566221169387690465689700) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2535301200335566221169387690465689700) ec53842_1252_1_2677) :=
  fun (k s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2535301200335566221169387690465689700) ec53842_1252_1_2677 (ec53842_1252_1_11895 k) (ec53842_1252_1_14728 s)

@[reducible] noncomputable def ec53842_1252_1_14853 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4792181948952390048795074340884) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4792181948952390048795074340884) ec53842_1252_1_2642) :=
  fun (k s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4792181948952390048795074340884) ec53842_1252_1_2642 (ec53842_1252_1_12207 s) (ec53842_1252_1_14707 k s)

@[reducible] noncomputable def ec53842_1252_1_14861 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (k s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4835703278458516699086896028) ec53842_1252_1_2656 (ec53842_1252_1_14777 k s)

@[reducible] noncomputable def ec53842_1252_1_14863 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 483570327845851669908689606400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 483570327845851669908689606400) ec53842_1252_1_2539) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 483570327845851669908689606400) ec53842_1252_1_2539 ec53842_1252_1_3009 (ec53842_1252_1_14755 s)

@[reducible] noncomputable def ec53842_1252_1_14883 :
    Nat → Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 21778071482940056827133360095977692463108) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21778071482940056827133360095977692463108) ec53842_1252_1_2847) :=
  fun (S k d s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 21778071482940056827133360095977692463108) ec53842_1252_1_2847 (ec53842_1252_1_12481 k d) (ec53842_1252_1_14698 S k d s)

@[reducible] noncomputable def ec53842_1252_1_14904 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 26596368031521841844977711600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26596368031521841844977711600) ec53842_1252_1_2806) :=
  fun (k s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 26596368031521841844977711600) ec53842_1252_1_2806 (ec53842_1252_1_11878 s) (ec53842_1252_1_14761 k s)

@[reducible] noncomputable def ec53842_1252_1_14911 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4835703278458516699086877600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278458516699086877600) ec53842_1252_1_2794) :=
  fun (k s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4835703278458516699086877600) ec53842_1252_1_2794 (ec53842_1252_1_11878 s) (ec53842_1252_1_14751 k s)

@[reducible] noncomputable def ec53842_1252_1_14928 :
    Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6247538564456075083043115016763868285252403200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6247538564456075083043115016763868285252403200) ec53842_1252_1_2756) :=
  fun (c k s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6247538564456075083043115016763868285252403200) ec53842_1252_1_2756 (ec53842_1252_1_12082 s) (ec53842_1252_1_14792 c k s)

@[reducible] noncomputable def ec53842_1252_1_14929 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (k s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 26596368031521841844977711600) ec53842_1252_1_3038 (ec53842_1252_1_14904 k s)

@[reducible] noncomputable def ec53842_1252_1_14936 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (k s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4835703278458516699086877600) ec53842_1252_1_2985 (ec53842_1252_1_14911 k s)

@[reducible] noncomputable def ec53842_1252_1_14964 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5270916573519783202004673083600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5270916573519783202004673083600) ec53842_1252_1_2801) :=
  fun (k s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5270916573519783202004673083600) ec53842_1252_1_2801 (ec53842_1252_1_12169 k) (ec53842_1252_1_14831 k s)

@[reducible] noncomputable def ec53842_1252_1_14965 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2535301200335566221169387690465689700) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2535301200335566221169387690465689700) ec53842_1252_1_2843) :=
  fun (k s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2535301200335566221169387690465689700) ec53842_1252_1_2843 (ec53842_1252_1_12169 k) (ec53842_1252_1_14848 k s)

@[reducible] noncomputable def ec53842_1252_1_14967 :
    (ι : Type) → Fintype ι → Nat → Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10883591223599295816002223550863929053282304) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10883591223599295816002223550863929053282304) ec53842_1252_1_2416) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (c k d s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 10883591223599295816002223550863929053282304) ec53842_1252_1_2416 (ec53842_1252_1_13221 ι ec_h0 c d s) (ec53842_1252_1_14695 ι ec_h0 c k s)

@[reducible] noncomputable def ec53842_1252_1_14969 :
    (ι : Type) → Fintype ι → Nat → Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 653336699970331114869681998042718005170274304) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 653336699970331114869681998042718005170274304) ec53842_1252_1_2376) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (c k d s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 653336699970331114869681998042718005170274304) ec53842_1252_1_2376 (ec53842_1252_1_13192 ι ec_h0 c d s) (ec53842_1252_1_14694 ι ec_h0 c k s)

@[reducible] noncomputable def ec53842_1252_1_14970 :
    (ι : Type) → Fintype ι → Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 126752383275035493939602143762186440) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 126752383275035493939602143762186440) ec53842_1252_1_2808) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (c k s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 126752383275035493939602143762186440) ec53842_1252_1_2808 (ec53842_1252_1_12228 s) (ec53842_1252_1_14830 ι ec_h0 c k s)

@[reducible] noncomputable def ec53842_1252_1_14972 :
    (ι : Type) → Fintype ι → Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10128528054038388995581923219210440) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10128528054038388995581923219210440) ec53842_1252_1_2822) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (c k s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 10128528054038388995581923219210440) ec53842_1252_1_2822 (ec53842_1252_1_12206 s) (ec53842_1252_1_14828 ι ec_h0 c k s)

@[reducible] noncomputable def ec53842_1252_1_14973 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2535301200335566221169387690360832100) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2535301200335566221169387690360832100) ec53842_1252_1_2895) :=
  fun (k s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2535301200335566221169387690360832100) ec53842_1252_1_2895 (ec53842_1252_1_12169 k) (ec53842_1252_1_14841 k s)

@[reducible] noncomputable def ec53842_1252_1_14974 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4792181948952390048795074340884) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4792181948952390048795074340884) ec53842_1252_1_2761) :=
  fun (k s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4792181948952390048795074340884) ec53842_1252_1_2761 (ec53842_1252_1_12169 k) (ec53842_1252_1_14853 k s)

@[reducible] noncomputable def ec53842_1252_1_14987 :
    (ι : Type) → Fintype ι → Nat → Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 332306998941393264965510945419558916) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 332306998941393264965510945419558916) ec53842_1252_1_2631) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 332306998941393264965510945419558916) ec53842_1252_1_2631 (ec53842_1252_1_12769 k d) (ec53842_1252_1_14748 ι ec_h0 C c k d)

@[reducible] noncomputable def ec53842_1252_1_14993 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 483570327845851669908689606400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 483570327845851669908689606400) ec53842_1252_1_2601) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 483570327845851669908689606400) ec53842_1252_1_2601 (ec53842_1252_1_12207 s) (ec53842_1252_1_14863 s)

@[reducible] noncomputable def ec53842_1252_1_15002 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (k s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5270916573519783202004673083600) ec53842_1252_1_2944 (ec53842_1252_1_14964 k s)

@[reducible] noncomputable def ec53842_1252_1_15008 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (k s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2535301200335566221169387690465689700) ec53842_1252_1_3046 (ec53842_1252_1_14965 k s)

@[reducible] noncomputable def ec53842_1252_1_15009 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (k s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2535301200335566221169387690360832100) ec53842_1252_1_3082 (ec53842_1252_1_14973 k s)

@[reducible] noncomputable def ec53842_1252_1_15012 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (k s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4792181948952390048795074340884) ec53842_1252_1_2968 (ec53842_1252_1_14974 k s)

@[reducible] noncomputable def ec53842_1252_1_15086 :
    (ι : Type) → Fintype ι → Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10128528054038388995581923219210440) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10128528054038388995581923219210440) ec53842_1252_1_3001) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (c k s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 10128528054038388995581923219210440) ec53842_1252_1_3001 (ec53842_1252_1_11878 s) (ec53842_1252_1_14972 ι ec_h0 c k s)

@[reducible] noncomputable def ec53842_1252_1_15087 :
    (ι : Type) → Fintype ι → Nat → Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 653336699970331114869681998042718005170274304) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 653336699970331114869681998042718005170274304) ec53842_1252_1_2697) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (c k d s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 653336699970331114869681998042718005170274304) ec53842_1252_1_2697 (ec53842_1252_1_11916 d) (ec53842_1252_1_14969 ι ec_h0 c k d s)

@[reducible] noncomputable def ec53842_1252_1_15089 :
    (ι : Type) → Fintype ι → Nat → Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10883591223599295816002223550863929053282304) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10883591223599295816002223550863929053282304) ec53842_1252_1_2586) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (c k d s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 10883591223599295816002223550863929053282304) ec53842_1252_1_2586 (ec53842_1252_1_11916 d) (ec53842_1252_1_14967 ι ec_h0 c k d s)

@[reducible] noncomputable def ec53842_1252_1_15092 :
    Nat → Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 21778071482940056827133360095977692463108) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21778071482940056827133360095977692463108) ec53842_1252_1_3010) :=
  fun (S k d s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 21778071482940056827133360095977692463108) ec53842_1252_1_3010 (ec53842_1252_1_12769 k d) (ec53842_1252_1_14883 S k d s)

@[reducible] noncomputable def ec53842_1252_1_15097 :
    (ι : Type) → Fintype ι → Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 126752383275035493939602143762186440) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 126752383275035493939602143762186440) ec53842_1252_1_3059) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (c k s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 126752383275035493939602143762186440) ec53842_1252_1_3059 (ec53842_1252_1_11878 s) (ec53842_1252_1_14970 ι ec_h0 c k s)

@[reducible] noncomputable def ec53842_1252_1_15101 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 483570327845851669908689606400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 483570327845851669908689606400) ec53842_1252_1_2779) :=
  fun (k s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 483570327845851669908689606400) ec53842_1252_1_2779 (ec53842_1252_1_11895 k) (ec53842_1252_1_14993 s)

@[reducible] noncomputable def ec53842_1252_1_15142 :
    (ι : Type) → Fintype ι → Nat → Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 332306998941393264965510945419558916) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 332306998941393264965510945419558916) ec53842_1252_1_2800) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 332306998941393264965510945419558916) ec53842_1252_1_2800 (ec53842_1252_1_12446 d) (ec53842_1252_1_14987 ι ec_h0 C c k d)

@[reducible] noncomputable def ec53842_1252_1_15167 :
    (ι : Type) → Fintype ι → Nat → Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 332306998941393264965510945419558916) ec53842_1252_1_3034 (ec53842_1252_1_15142 ι ec_h0 C c k d)

@[reducible] noncomputable def ec53842_1252_1_15182 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 483570327845851669908689606400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 483570327845851669908689606400) ec53842_1252_1_3003) :=
  fun (k s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 483570327845851669908689606400) ec53842_1252_1_3003 (ec53842_1252_1_12169 k) (ec53842_1252_1_15101 k s)

@[reducible] noncomputable def ec53842_1252_1_15186 :
    Nat → Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 21778071482940056827133360095977692463108) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21778071482940056827133360095977692463108) ec53842_1252_1_3359) :=
  fun (S k d s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 21778071482940056827133360095977692463108) ec53842_1252_1_3359 (ec53842_1252_1_12446 d) (ec53842_1252_1_15092 S k d s)

@[reducible] noncomputable def ec53842_1252_1_15191 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (k s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 483570327845851669908689606400) ec53842_1252_1_3174 (ec53842_1252_1_15182 k s)

@[reducible] noncomputable def ec53842_1252_1_15199 :
    Nat → Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (S k d s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21778071482940056827133360095977692463108) ec53842_1252_1_3388 (ec53842_1252_1_15186 S k d s)

@[reducible] noncomputable def ec53842_1252_1_15231 :
    (ι : Type) → Fintype ι → Nat → Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 653336699970331114869681998042718005170274304) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 653336699970331114869681998042718005170274304) ec53842_1252_1_2787) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (c k d s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 653336699970331114869681998042718005170274304) ec53842_1252_1_2787 (ec53842_1252_1_12976 ι ec_h0 c s) (ec53842_1252_1_15087 ι ec_h0 c k d s)

@[reducible] noncomputable def ec53842_1252_1_15235 :
    (ι : Type) → Fintype ι → Nat → Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10883591223599295816002223550863929053282304) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10883591223599295816002223550863929053282304) ec53842_1252_1_2891) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (c k d s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 10883591223599295816002223550863929053282304) ec53842_1252_1_2891 (ec53842_1252_1_12914 ι ec_h0 c s) (ec53842_1252_1_15089 ι ec_h0 c k d s)

@[reducible] noncomputable def ec53842_1252_1_15250 :
    (ι : Type) → Fintype ι → Nat → Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 126752383275035493939602143762186440) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 126752383275035493939602143762186440) ec53842_1252_1_3323) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (c k d s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 126752383275035493939602143762186440) ec53842_1252_1_3323 (ec53842_1252_1_13192 ι ec_h0 c d s) (ec53842_1252_1_15097 ι ec_h0 c k s)

@[reducible] noncomputable def ec53842_1252_1_15251 :
    (ι : Type) → Fintype ι → Nat → Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10128528054038388995581923219210440) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10128528054038388995581923219210440) ec53842_1252_1_3229) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (c k d s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 10128528054038388995581923219210440) ec53842_1252_1_3229 (ec53842_1252_1_13221 ι ec_h0 c d s) (ec53842_1252_1_15086 ι ec_h0 c k s)

@[reducible] noncomputable def ec53842_1252_1_15271 :
    (ι : Type) → Fintype ι → Nat → Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10128528054038388995581923219210440) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10128528054038388995581923219210440) ec53842_1252_1_3439) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (c k d s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 10128528054038388995581923219210440) ec53842_1252_1_3439 (ec53842_1252_1_11916 d) (ec53842_1252_1_15251 ι ec_h0 c k d s)

@[reducible] noncomputable def ec53842_1252_1_15273 :
    (ι : Type) → Fintype ι → Nat → Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 126752383275035493939602143762186440) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 126752383275035493939602143762186440) ec53842_1252_1_3502) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (c k d s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 126752383275035493939602143762186440) ec53842_1252_1_3502 (ec53842_1252_1_11916 d) (ec53842_1252_1_15250 ι ec_h0 c k d s)

@[reducible] noncomputable def ec53842_1252_1_15300 :
    (ι : Type) → Fintype ι → Nat → Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10128528054038388995581923219210440) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10128528054038388995581923219210440) ec53842_1252_1_3661) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (c k d s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 10128528054038388995581923219210440) ec53842_1252_1_3661 (ec53842_1252_1_12297 s) (ec53842_1252_1_15271 ι ec_h0 c k d s)

@[reducible] noncomputable def ec53842_1252_1_15301 :
    (ι : Type) → Fintype ι → Nat → Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 126752383275035493939602143762186440) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 126752383275035493939602143762186440) ec53842_1252_1_3674) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (c k d s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 126752383275035493939602143762186440) ec53842_1252_1_3674 (ec53842_1252_1_12299 s) (ec53842_1252_1_15273 ι ec_h0 c k d s)

@[reducible] noncomputable def ec53842_1252_1_15376 :
    (ι : Type) → Fintype ι → Nat → Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 126752383275035493939602143762186440) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 126752383275035493939602143762186440) ec53842_1252_1_3855) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (c k d s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 126752383275035493939602143762186440) ec53842_1252_1_3855 (ec53842_1252_1_12976 ι ec_h0 c s) (ec53842_1252_1_15301 ι ec_h0 c k d s)

@[reducible] noncomputable def ec53842_1252_1_15377 :
    (ι : Type) → Fintype ι → Nat → Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10128528054038388995581923219210440) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10128528054038388995581923219210440) ec53842_1252_1_3834) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (c k d s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 10128528054038388995581923219210440) ec53842_1252_1_3834 (ec53842_1252_1_12914 ι ec_h0 c s) (ec53842_1252_1_15300 ι ec_h0 c k d s)

@[reducible] noncomputable def ec53842_1252_1_17635 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 316907814353778891874657632272) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 316907814353778891874657632272) ec53842_1252_1_1055) :=
  fun (k d : Nat) ↦ ec53842_1252_1_13947 k d

@[reducible] noncomputable def ec53842_1252_1_17636 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 316907814353778891874657632272) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 316907814353778891874657632272) ec53842_1252_1_395) :=
  fun (k d : Nat) ↦ ec53842_1252_1_13022 k d

@[reducible] noncomputable def ec53842_1252_1_17639 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 316907814353778891874657632272) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 316907814353778891874657632272) ec53842_1252_1_681) :=
  fun (k d : Nat) ↦ ec53842_1252_1_13576 k d

@[reducible] noncomputable def ec53842_1252_1_17641 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 316907814353778891874657632272) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 316907814353778891874657632272) ec53842_1252_1_279) :=
  fun (k d : Nat) ↦ ec53842_1252_1_12934 k d

@[reducible] noncomputable def ec53842_1252_1_17646 :
    Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 316907814353778891874657632272) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 316907814353778891874657632272) ec53842_1252_1_2133) :=
  fun (k d s : Nat) ↦ ec53842_1252_1_14434 k d s

@[reducible] noncomputable def ec53842_1252_1_17650 :
    Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 316907814353778891874657632272) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 316907814353778891874657632272) ec53842_1252_1_2422) :=
  fun (k d s : Nat) ↦ ec53842_1252_1_14637 k d s

@[reducible] noncomputable def ec53842_1252_1_17664 :
    Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 316907814353778891874657632272) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 316907814353778891874657632272) ec53842_1252_1_2078) :=
  fun (k d s : Nat) ↦ ec53842_1252_1_14216 k d s

@[reducible] noncomputable def ec53842_1252_1_18358 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20615485181679236) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20615485181679236) ec53842_1252_1_1846) :=
  fun (k s : Nat) ↦ ec53842_1252_1_13893 k s

@[reducible] noncomputable def ec53842_1252_1_18359 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (k s : Nat) ↦ ec53842_1252_1_14243 k s

@[reducible] noncomputable def ec53842_1252_1_18365 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20615485181679236) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20615485181679236) ec53842_1252_1_1417) :=
  fun (k s : Nat) ↦ ec53842_1252_1_13665 k s

@[reducible] noncomputable def ec53842_1252_1_18367 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20615485181679236) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20615485181679236) ec53842_1252_1_1213) :=
  fun (k s : Nat) ↦ ec53842_1252_1_13250 k s

@[reducible] noncomputable def ec53842_1252_1_18516 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 21778071482940056827133360095977692463108) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21778071482940056827133360095977692463108) ec53842_1252_1_432) :=
  fun (k d : Nat) ↦ ec53842_1252_1_12680 k d

@[reducible] noncomputable def ec53842_1252_1_18661 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 52612451669628661686064993776) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 52612451669628661686064993776) ec53842_1252_1_1881) :=
  fun (k s : Nat) ↦ ec53842_1252_1_14597 k s

@[reducible] noncomputable def ec53842_1252_1_18663 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 52612451669628661686064993776) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 52612451669628661686064993776) ec53842_1252_1_1130) :=
  fun (k s : Nat) ↦ ec53842_1252_1_14142 k s

@[reducible] noncomputable def ec53842_1252_1_18794 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (k d : Nat) ↦ ec53842_1252_1_14082 k d

@[reducible] noncomputable def ec53842_1252_1_18796 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3486039150627630854305293009280) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3486039150627630854305293009280) ec53842_1252_1_804) :=
  fun (k d : Nat) ↦ ec53842_1252_1_12867 k d

@[reducible] noncomputable def ec53842_1252_1_18801 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4835703278458516694630412) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278458516694630412) ec53842_1252_1_485) :=
  fun (k d : Nat) ↦ ec53842_1252_1_13568 k d

@[reducible] noncomputable def ec53842_1252_1_18802 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4835703278458516699086880) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278458516699086880) ec53842_1252_1_1094) :=
  fun (k d : Nat) ↦ ec53842_1252_1_13909 k d

@[reducible] noncomputable def ec53842_1252_1_18816 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (k d : Nat) ↦ ec53842_1252_1_13895 k d

@[reducible] noncomputable def ec53842_1252_1_18831 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (k d : Nat) ↦ ec53842_1252_1_14283 k d

@[reducible] noncomputable def ec53842_1252_1_18835 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 316912650057057350099298156548) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 316912650057057350099298156548) ec53842_1252_1_167) :=
  fun (k d : Nat) ↦ ec53842_1252_1_12950 k d

@[reducible] noncomputable def ec53842_1252_1_18839 :
    (ι : Type) → Fintype ι → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 332306998941393264965510945419558916) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 332306998941393264965510945419558916) ec53842_1252_1_661) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d : Nat) ↦ ec53842_1252_1_13721 ι ec_h0 d

@[reducible] noncomputable def ec53842_1252_1_18854 :
    (ι : Type) → Fintype ι → Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) (nat_lit 1)) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) ↦ ec53842_1252_1_12948 ι ec_h0 C c d

@[reducible] noncomputable def ec53842_1252_1_18886 :
    (ι : Type) → Fintype ι → Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) ↦ ec53842_1252_1_12988 ι ec_h0 C c d

@[reducible] noncomputable def ec53842_1252_1_18962 :
    (ι : Type) → Fintype ι → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 332306998941393264965510945419558916) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 332306998941393264965510945419558916) ec53842_1252_1_661) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d : Nat) ↦ ec53842_1252_1_18839 ι ec_h0 d

@[reducible] noncomputable def ec53842_1252_1_18986 :
    (ι : Type) → Fintype ι → Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) (nat_lit 1)) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) ↦ ec53842_1252_1_18854 ι ec_h0 C c d

@[reducible] noncomputable def ec53842_1252_1_19027 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3486039150627630854305293009280) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3486039150627630854305293009280) ec53842_1252_1_804) :=
  fun (k d : Nat) ↦ ec53842_1252_1_18796 k d

@[reducible] noncomputable def ec53842_1252_1_19029 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4835703278458516699086880) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278458516699086880) ec53842_1252_1_1094) :=
  fun (k d : Nat) ↦ ec53842_1252_1_18802 k d

@[reducible] noncomputable def ec53842_1252_1_19041 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (k d : Nat) ↦ ec53842_1252_1_18831 k d

@[reducible] noncomputable def ec53842_1252_1_19061 :
    (ι : Type) → Fintype ι → Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) ↦ ec53842_1252_1_18886 ι ec_h0 C c d

@[reducible] noncomputable def ec53842_1252_1_19205 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec53842_1252_1_519) :=
  fun (C d : Nat) ↦ ec53842_1252_1_12836 C d

@[reducible] noncomputable def ec53842_1252_1_19206 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (C d : Nat) ↦ ec53842_1252_1_12922 C d

@[reducible] noncomputable def ec53842_1252_1_19217 :
    (ι : Type) → Fintype ι → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C : Nat) ↦ ec53842_1252_1_11822 ι ec_h0 C

@[reducible] noncomputable def ec53842_1252_1_19225 :
    (ι : Type) → Fintype ι → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C : Nat) ↦ ec53842_1252_1_11910 ι ec_h0 C

@[reducible] noncomputable def ec53842_1252_1_19230 :
    (ι : Type) → Fintype ι → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec53842_1252_1_62) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C : Nat) ↦ ec53842_1252_1_11830 ι ec_h0 C

@[reducible] noncomputable def ec53842_1252_1_19269 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (C d : Nat) ↦ ec53842_1252_1_12782 C d

@[reducible] noncomputable def ec53842_1252_1_19271 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec53842_1252_1_519) :=
  fun (C d : Nat) ↦ ec53842_1252_1_12686 C d

@[reducible] noncomputable def ec53842_1252_1_19322 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec53842_1252_1_519) :=
  fun (C d : Nat) ↦ ec53842_1252_1_12865 C d

@[reducible] noncomputable def ec53842_1252_1_19330 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (C d : Nat) ↦ ec53842_1252_1_12929 C d

@[reducible] noncomputable def ec53842_1252_1_19509 :
    (ι : Type) → Fintype ι → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (ι : Type) (ec_h0 : Fintype ι) ↦ ec53842_1252_1_11752 ι ec_h0

@[reducible] noncomputable def ec53842_1252_1_19510 :
    (ι : Type) → Fintype ι → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (ι : Type) (ec_h0 : Fintype ι) ↦ ec53842_1252_1_11769 ι ec_h0

@[reducible] noncomputable def ec53842_1252_1_19525 :
    (ι : Type) → Fintype ι → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) ec53842_1252_1_120) :=
  fun (ι : Type) (ec_h0 : Fintype ι) ↦ ec53842_1252_1_11759 ι ec_h0

@[reducible] noncomputable def ec53842_1252_1_19681 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6247538564456075083043115016763868285252403200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6247538564456075083043115016763868285252403200) ec53842_1252_1_1613) :=
  fun (c s : Nat) ↦ ec53842_1252_1_14047 c s

@[reducible] noncomputable def ec53842_1252_1_19686 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2176066475306332514589087402000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2176066475306332514589087402000) ec53842_1252_1_1834) :=
  fun (k s : Nat) ↦ ec53842_1252_1_14202 k s

@[reducible] noncomputable def ec53842_1252_1_19691 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1208925819614629174771719000800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1208925819614629174771719000800) ec53842_1252_1_1375) :=
  fun (k s : Nat) ↦ ec53842_1252_1_13899 k s

@[reducible] noncomputable def ec53842_1252_1_19696 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3600127704648171500445806374896543088) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3600127704648171500445806374896543088) ec53842_1252_1_2679) :=
  fun (k s : Nat) ↦ ec53842_1252_1_14732 k s

@[reducible] noncomputable def ec53842_1252_1_19697 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3310089766545638466850400064921246918579400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3310089766545638466850400064921246918579400) ec53842_1252_1_2478) :=
  fun (k s : Nat) ↦ ec53842_1252_1_14260 k s

@[reducible] noncomputable def ec53842_1252_1_19700 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2176066475306332514589087402000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2176066475306332514589087402000) ec53842_1252_1_2308) :=
  fun (k s : Nat) ↦ ec53842_1252_1_14480 k s

@[reducible] noncomputable def ec53842_1252_1_19701 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (k s : Nat) ↦ ec53842_1252_1_14153 k s

@[reducible] noncomputable def ec53842_1252_1_19704 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2176066475306332514589087402000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2176066475306332514589087402000) ec53842_1252_1_1515) :=
  fun (k s : Nat) ↦ ec53842_1252_1_13939 k s

@[reducible] noncomputable def ec53842_1252_1_19711 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3310089766545638466850400064921246918579400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3310089766545638466850400064921246918579400) ec53842_1252_1_2619) :=
  fun (k s : Nat) ↦ ec53842_1252_1_14545 k s

@[reducible] noncomputable def ec53842_1252_1_19714 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (k s : Nat) ↦ ec53842_1252_1_13988 k s

@[reducible] noncomputable def ec53842_1252_1_19718 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 332124457259796103210141292332006181200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 332124457259796103210141292332006181200) ec53842_1252_1_1746) :=
  fun (k s : Nat) ↦ ec53842_1252_1_14037 k s

@[reducible] noncomputable def ec53842_1252_1_19721 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3310089766545638466850400064921246918579400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3310089766545638466850400064921246918579400) ec53842_1252_1_2247) :=
  fun (k s : Nat) ↦ ec53842_1252_1_14129 k s

@[reducible] noncomputable def ec53842_1252_1_19722 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (k s : Nat) ↦ ec53842_1252_1_14282 k s

@[reducible] noncomputable def ec53842_1252_1_19723 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3600127704648171500445806374896543088) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3600127704648171500445806374896543088) ec53842_1252_1_2163) :=
  fun (k s : Nat) ↦ ec53842_1252_1_14325 k s

@[reducible] noncomputable def ec53842_1252_1_19727 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 950737949639244690543631748020317560) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 950737949639244690543631748020317560) ec53842_1252_1_1889) :=
  fun (k s : Nat) ↦ ec53842_1252_1_14451 k s

@[reducible] noncomputable def ec53842_1252_1_19730 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3310089766545638466850400064921246918579400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3310089766545638466850400064921246918579400) ec53842_1252_1_1425) :=
  fun (k s : Nat) ↦ ec53842_1252_1_13518 k s

@[reducible] noncomputable def ec53842_1252_1_19731 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1773580496000225252146077836982722630556514133200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_638) :=
  fun (k s : Nat) ↦ ec53842_1252_1_12965 k s

@[reducible] noncomputable def ec53842_1252_1_19735 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3600127704648171500445806374896543088) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3600127704648171500445806374896543088) ec53842_1252_1_2466) :=
  fun (k s : Nat) ↦ ec53842_1252_1_14580 k s

@[reducible] noncomputable def ec53842_1252_1_19742 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3310089766545638466850400064921246918579400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3310089766545638466850400064921246918579400) ec53842_1252_1_2754) :=
  fun (k s : Nat) ↦ ec53842_1252_1_14700 k s

@[reducible] noncomputable def ec53842_1252_1_19743 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 190658605344196358897279427811492541235300) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 190658605344196358897279427811492541235300) ec53842_1252_1_662) :=
  fun (c s : Nat) ↦ ec53842_1252_1_13462 c s

@[reducible] noncomputable def ec53842_1252_1_19745 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3310089766545638466850400064921246918579400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3310089766545638466850400064921246918579400) ec53842_1252_1_1015) :=
  fun (k s : Nat) ↦ ec53842_1252_1_12964 k s

@[reducible] noncomputable def ec53842_1252_1_19749 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 950737949639244690543631748020317560) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 950737949639244690543631748020317560) ec53842_1252_1_1645) :=
  fun (k s : Nat) ↦ ec53842_1252_1_14191 k s

@[reducible] noncomputable def ec53842_1252_1_19757 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 332124457259796103210141292332006181200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 332124457259796103210141292332006181200) ec53842_1252_1_1156) :=
  fun (k s : Nat) ↦ ec53842_1252_1_13718 k s

@[reducible] noncomputable def ec53842_1252_1_19760 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3310089766545638466850400064921246918579400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3310089766545638466850400064921246918579400) ec53842_1252_1_1991) :=
  fun (k s : Nat) ↦ ec53842_1252_1_13833 k s

@[reducible] noncomputable def ec53842_1252_1_19771 :
    Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6247538564456075083043115016763868285252403200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6247538564456075083043115016763868285252403200) ec53842_1252_1_2535) :=
  fun (c k s : Nat) ↦ ec53842_1252_1_14642 c k s

@[reducible] noncomputable def ec53842_1252_1_19773 :
    Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6247538564456075083043115016763868285252403200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6247538564456075083043115016763868285252403200) ec53842_1252_1_2182) :=
  fun (c k s : Nat) ↦ ec53842_1252_1_14455 c k s

@[reducible] noncomputable def ec53842_1252_1_19777 :
    Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 190658605344196358897279427811492541235300) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 190658605344196358897279427811492541235300) ec53842_1252_1_1833) :=
  fun (c k s : Nat) ↦ ec53842_1252_1_14255 c k s

@[reducible] noncomputable def ec53842_1252_1_19778 :
    Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6247538564456075083043115016763868285252403200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6247538564456075083043115016763868285252403200) ec53842_1252_1_2756) :=
  fun (c k s : Nat) ↦ ec53842_1252_1_14928 c k s

@[reducible] noncomputable def ec53842_1252_1_19779 :
    Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6247538564456075083043115016763868285252403200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6247538564456075083043115016763868285252403200) ec53842_1252_1_1857) :=
  fun (c k s : Nat) ↦ ec53842_1252_1_14239 c k s

@[reducible] noncomputable def ec53842_1252_1_19784 :
    Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6247538564456075083043115016763868285252403200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6247538564456075083043115016763868285252403200) ec53842_1252_1_2589) :=
  fun (c k s : Nat) ↦ ec53842_1252_1_14792 c k s

@[reducible] noncomputable def ec53842_1252_1_19789 :
    Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 190658605344196358897279427811492541235300) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 190658605344196358897279427811492541235300) ec53842_1252_1_1376) :=
  fun (c k s : Nat) ↦ ec53842_1252_1_14016 c k s

@[reducible] noncomputable def ec53842_1252_1_19790 :
    Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 190658605344196358897279427811492541235300) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 190658605344196358897279427811492541235300) ec53842_1252_1_1073) :=
  fun (c k s : Nat) ↦ ec53842_1252_1_13787 c k s

@[reducible] noncomputable def ec53842_1252_1_19892 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_225 (ec53842_1252_1_19703 s B) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

@[reducible] noncomputable def ec53842_1252_1_19904 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 311537811512089657728718793760513196052) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 311537811512089657728718793760513196052) ec53842_1252_1_846) :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_1108 (ec53842_1252_1_19754 B) (ec53842_1252_1_12516 s)

@[reducible] noncomputable def ec53842_1252_1_19927 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24474148811192214834459761967116) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24474148811192214834459761967116) ec53842_1252_1_108) :=
  fun (s : Nat) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24474148811192214834459761967116) ec53842_1252_1_108 (ec53842_1252_1_19703 s B) ec53842_1252_1_1754

@[reducible] noncomputable def ec53842_1252_1_19937 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12237074405596107417229885440004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12237074405596107417229885440004) ec53842_1252_1_10) :=
  fun (s : Nat) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12237074405596107417229885440004) ec53842_1252_1_10 (ec53842_1252_1_19703 s B) ec53842_1252_1_1787

@[reducible] noncomputable def ec53842_1252_1_19944 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 70837317968069817973080068) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 70837317968069817973080068) ec53842_1252_1_258) :=
  fun (s : Nat) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 70837317968069817973080068) ec53842_1252_1_258 (ec53842_1252_1_19734 s B) ec53842_1252_1_1712

@[reducible] noncomputable def ec53842_1252_1_19972 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 311537811512089657728718793760513196052) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 311537811512089657728718793760513196052) ec53842_1252_1_318) :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_454 (ec53842_1252_1_19906 s B) ec53842_1252_1_1462

@[reducible] noncomputable def ec53842_1252_1_19976 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 104) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 104) ec53842_1252_1_545) :=
  fun (s : Nat) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 104) ec53842_1252_1_545 (ec53842_1252_1_19754 B) (ec53842_1252_1_12748 s)

@[reducible] noncomputable def ec53842_1252_1_20030 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 186722937097108572650602508) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 186722937097108572650602508) ec53842_1252_1_275) :=
  fun (s : Nat) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 186722937097108572650602508) ec53842_1252_1_275 (ec53842_1252_1_19811 s B) ec53842_1252_1_1494

@[reducible] noncomputable def ec53842_1252_1_20042 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 311537811512089657728718793760513196052) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 311537811512089657728718793760513196052) ec53842_1252_1_1091) :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_1427 (ec53842_1252_1_12288 s) (ec53842_1252_1_19904 s B)

@[reducible] noncomputable def ec53842_1252_1_20057 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec53842_1252_1_69) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_511 (ec53842_1252_1_19999 s p) ec53842_1252_1_1555

@[reducible] noncomputable def ec53842_1252_1_20062 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1080891692628018462732) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1080891692628018462732) ec53842_1252_1_383) :=
  fun (s : Nat) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1080891692628018462732) ec53842_1252_1_383 (ec53842_1252_1_19837 s B) (ec53842_1252_1_12713 s)

@[reducible] noncomputable def ec53842_1252_1_20073 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec53842_1252_1_69) :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_511 (ec53842_1252_1_19968 s B) ec53842_1252_1_1555

@[reducible] noncomputable def ec53842_1252_1_20074 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 311537811512089657728718793760513196052) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 311537811512089657728718793760513196052) ec53842_1252_1_364) :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_728 ec53842_1252_1_984 (ec53842_1252_1_19972 s B)

@[reducible] noncomputable def ec53842_1252_1_20084 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 136) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 136) ec53842_1252_1_410) :=
  fun (s : Nat) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 136) ec53842_1252_1_410 (ec53842_1252_1_19811 s B) (ec53842_1252_1_13207 s)

@[reducible] noncomputable def ec53842_1252_1_20097 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_225 (ec53842_1252_1_19973 s p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

@[reducible] noncomputable def ec53842_1252_1_20103 :
    Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4352132950612665029178174806400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4352132950612665029178174806400) ec53842_1252_1_446) :=
  fun (p : Nat.Primes) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4352132950612665029178174806400) ec53842_1252_1_446 (ec53842_1252_1_19943 p) ec53842_1252_1_3134

@[reducible] noncomputable def ec53842_1252_1_20108 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec53842_1252_1_464) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_841 (ec53842_1252_1_20025 s p) ec53842_1252_1_4215

@[reducible] noncomputable def ec53842_1252_1_20113 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec53842_1252_1_62) :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_539 (ec53842_1252_1_19775 s B) (ec53842_1252_1_19892 s B)

@[reducible] noncomputable def ec53842_1252_1_20115 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4456456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) ec53842_1252_1_241) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_451 (ec53842_1252_1_20022 s p) ec53842_1252_1_1589

@[reducible] noncomputable def ec53842_1252_1_20123 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4642394470355423590391713103872) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4642394470355423590391713103872) ec53842_1252_1_193) :=
  fun (s : Nat) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4642394470355423590391713103872) ec53842_1252_1_193 (ec53842_1252_1_19968 s B) ec53842_1252_1_1526

@[reducible] noncomputable def ec53842_1252_1_20131 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_771 (ec53842_1252_1_20113 s B)

@[reducible] noncomputable def ec53842_1252_1_20137 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4980740) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4980740) ec53842_1252_1_219) :=
  fun (s : Nat) (p : Nat.Primes) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4980740) ec53842_1252_1_219 (ec53842_1252_1_19995 s p) ec53842_1252_1_1625

@[reducible] noncomputable def ec53842_1252_1_20146 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4642394470355423590391713103880) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4642394470355423590391713103880) ec53842_1252_1_95) :=
  fun (s : Nat) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4642394470355423590391713103880) ec53842_1252_1_95 (ec53842_1252_1_19968 s B) ec53842_1252_1_1532

@[reducible] noncomputable def ec53842_1252_1_20156 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4642394470355423590391717560324) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4642394470355423590391717560324) ec53842_1252_1_19) :=
  fun (s : Nat) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4642394470355423590391717560324) ec53842_1252_1_19 (ec53842_1252_1_19953 s B) ec53842_1252_1_1430

@[reducible] noncomputable def ec53842_1252_1_20157 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_1285 (ec53842_1252_1_20108 s p)

@[reducible] noncomputable def ec53842_1252_1_20161 :
    Nat → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3310089766545638466850400064921246918579400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3310089766545638466850400064921246918579400) ec53842_1252_1_2975) :=
  fun (k s : Nat) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3310089766545638466850400064921246918579400) ec53842_1252_1_2975 (ec53842_1252_1_19900 s B) (ec53842_1252_1_19742 k s)

@[reducible] noncomputable def ec53842_1252_1_20187 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_225 (ec53842_1252_1_20052 s p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

@[reducible] noncomputable def ec53842_1252_1_20191 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec53842_1252_1_62) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_12614 s (ec53842_1252_1_20097 s p)

@[reducible] noncomputable def ec53842_1252_1_20203 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32) ec53842_1252_1_356) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_754 (ec53842_1252_1_20099 s p) (ec53842_1252_1_13208 s)

@[reducible] noncomputable def ec53842_1252_1_20206 :
    Nat → Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1773580496000225252146077836982722630556514133200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_1045) :=
  fun (k s : Nat) (p : Nat.Primes) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_1045 (ec53842_1252_1_19973 s p) (ec53842_1252_1_19731 k s)

@[reducible] noncomputable def ec53842_1252_1_20207 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 186722937097108572650602508) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 186722937097108572650602508) ec53842_1252_1_517) :=
  fun (s : Nat) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 186722937097108572650602508) ec53842_1252_1_517 (ec53842_1252_1_12272 s) (ec53842_1252_1_20030 s B)

@[reducible] noncomputable def ec53842_1252_1_20209 :
    Nat → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 332124457259796103210141292332006181200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 332124457259796103210141292332006181200) ec53842_1252_1_1843) :=
  fun (k s : Nat) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 332124457259796103210141292332006181200) ec53842_1252_1_1843 (ec53842_1252_1_19984 s B) (ec53842_1252_1_19718 k s)

@[reducible] noncomputable def ec53842_1252_1_20215 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24474148811192214834459761967116) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24474148811192214834459761967116) ec53842_1252_1_428) :=
  fun (s : Nat) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24474148811192214834459761967116) ec53842_1252_1_428 (ec53842_1252_1_19775 s B) (ec53842_1252_1_19927 s B)

@[reducible] noncomputable def ec53842_1252_1_20220 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36) (nat_lit 1)) :=
  fun (s : Nat) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 36) (nat_lit 1) (ec53842_1252_1_20054 s B) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 36))

@[reducible] noncomputable def ec53842_1252_1_20221 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 70837317968069817973080068) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 70837317968069817973080068) ec53842_1252_1_551) :=
  fun (s : Nat) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 70837317968069817973080068) ec53842_1252_1_551 (ec53842_1252_1_19837 s B) (ec53842_1252_1_19944 s B)

@[reducible] noncomputable def ec53842_1252_1_20222 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4642394470355423590391713103872) ec53842_1252_1_483 (ec53842_1252_1_20123 s B)

@[reducible] noncomputable def ec53842_1252_1_20226 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 136) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 136) ec53842_1252_1_772) :=
  fun (s : Nat) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 136) ec53842_1252_1_772 (ec53842_1252_1_12419 s) (ec53842_1252_1_20084 s B)

@[reducible] noncomputable def ec53842_1252_1_20230 :
    Nat → Nat → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6247538564456075083043115016763868285252403200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6247538564456075083043115016763868285252403200) ec53842_1252_1_3044) :=
  fun (c k s : Nat) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6247538564456075083043115016763868285252403200) ec53842_1252_1_3044 (ec53842_1252_1_19984 s B) (ec53842_1252_1_19778 c k s)

@[reducible] noncomputable def ec53842_1252_1_20232 :
    Nat → Nat → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 190658605344196358897279427811492541235300) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 190658605344196358897279427811492541235300) ec53842_1252_1_2215) :=
  fun (c k s : Nat) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 190658605344196358897279427811492541235300) ec53842_1252_1_2215 (ec53842_1252_1_19984 s B) (ec53842_1252_1_19777 c k s)

@[reducible] noncomputable def ec53842_1252_1_20238 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 332124457259796103210141292332005772000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 332124457259796103210141292332005772000) ec53842_1252_1_1682) :=
  fun (s : Nat) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 332124457259796103210141292332005772000) ec53842_1252_1_1682 (ec53842_1252_1_20054 s B) (ec53842_1252_1_13819 s)

@[reducible] noncomputable def ec53842_1252_1_20243 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 176) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 176) (nat_lit 1)) :=
  fun (s : Nat) (p : Nat.Primes) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 176) (nat_lit 1) (ec53842_1252_1_20052 s p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 176))

@[reducible] noncomputable def ec53842_1252_1_20248 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12237074405596107417229885440004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12237074405596107417229885440004) ec53842_1252_1_348) :=
  fun (s : Nat) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12237074405596107417229885440004) ec53842_1252_1_348 (ec53842_1252_1_19811 s B) (ec53842_1252_1_19937 s B)

@[reducible] noncomputable def ec53842_1252_1_20252 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec53842_1252_1_62) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_539 (ec53842_1252_1_13028 s) (ec53842_1252_1_20187 s p)

@[reducible] noncomputable def ec53842_1252_1_20253 :
    Nat → Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 13611192907819111256651340604668876161527200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13611192907819111256651340604668876161527200) ec53842_1252_1_844) :=
  fun (k s : Nat) (p : Nat.Primes) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 13611192907819111256651340604668876161527200) ec53842_1252_1_844 (ec53842_1252_1_20099 s p) (ec53842_1252_1_12177 k)

@[reducible] noncomputable def ec53842_1252_1_20257 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1080891692628018462732) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1080891692628018462732) ec53842_1252_1_783) :=
  fun (s : Nat) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1080891692628018462732) ec53842_1252_1_783 (ec53842_1252_1_19754 B) (ec53842_1252_1_20062 s B)

@[reducible] noncomputable def ec53842_1252_1_20258 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4352132950612665029178174806400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4352132950612665029178174806400) ec53842_1252_1_732) :=
  fun (s : Nat) (p : Nat.Primes) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4352132950612665029178174806400) ec53842_1252_1_732 (ec53842_1252_1_11878 s) (ec53842_1252_1_20103 p)

@[reducible] noncomputable def ec53842_1252_1_20261 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1951035452224365405039452209157621699911154500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1951035452224365405039452209157621699911154500) ec53842_1252_1_729) :=
  fun (s : Nat) (p : Nat.Primes) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1951035452224365405039452209157621699911154500) ec53842_1252_1_729 (ec53842_1252_1_20096 s p) (ec53842_1252_1_13127 s)

@[reducible] noncomputable def ec53842_1252_1_20273 :
    Nat → Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2176066475306332514589087402000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2176066475306332514589087402000) ec53842_1252_1_2473) :=
  fun (k s : Nat) (p : Nat.Primes) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2176066475306332514589087402000) ec53842_1252_1_2473 (ec53842_1252_1_20065 s p) (ec53842_1252_1_19700 k s)

@[reducible] noncomputable def ec53842_1252_1_20284 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2176066475306332514589087402400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2176066475306332514589087402400) ec53842_1252_1_692) :=
  fun (s : Nat) (p : Nat.Primes) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2176066475306332514589087402400) ec53842_1252_1_692 (ec53842_1252_1_20174 s p) ec53842_1252_1_6551

@[reducible] noncomputable def ec53842_1252_1_20285 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4980740) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4980740) ec53842_1252_1_405) :=
  fun (s : Nat) (p : Nat.Primes) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4980740) ec53842_1252_1_405 (ec53842_1252_1_12151 s) (ec53842_1252_1_20137 s p)

@[reducible] noncomputable def ec53842_1252_1_20287 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 24474148811192214834459761967116) ec53842_1252_1_787 (ec53842_1252_1_20215 s B)

@[reducible] noncomputable def ec53842_1252_1_20297 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12237074405596107417229885440004) ec53842_1252_1_671 (ec53842_1252_1_20248 s B)

@[reducible] noncomputable def ec53842_1252_1_20298 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20763508359450288047528906652204634295600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20763508359450288047528906652204634295600) (nat_lit 1)) :=
  fun (s : Nat) (p : Nat.Primes) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20763508359450288047528906652204634295600) (nat_lit 1) (ec53842_1252_1_20183 s p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20763508359450288047528906652204634295600))

@[reducible] noncomputable def ec53842_1252_1_20301 :
    Nat → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3600127704648171500445806374896543088) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3600127704648171500445806374896543088) ec53842_1252_1_2840) :=
  fun (k s : Nat) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3600127704648171500445806374896543088) ec53842_1252_1_2840 (ec53842_1252_1_20134 s B) (ec53842_1252_1_19696 k s)

@[reducible] noncomputable def ec53842_1252_1_20303 :
    Nat → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3310089766545638466850400064921246918579400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3310089766545638466850400064921246918579400) ec53842_1252_1_3254) :=
  fun (k s : Nat) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3310089766545638466850400064921246918579400) ec53842_1252_1_3254 (ec53842_1252_1_19734 s B) (ec53842_1252_1_20161 k s B)

@[reducible] noncomputable def ec53842_1252_1_20306 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 70837317968069817973080068) ec53842_1252_1_812 (ec53842_1252_1_20221 s B)

@[reducible] noncomputable def ec53842_1252_1_20310 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 311537811512089657728718793760513196052) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 311537811512089657728718793760513196052) ec53842_1252_1_1606) :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_1948 (ec53842_1252_1_19953 s B) (ec53842_1252_1_20042 s B)

@[reducible] noncomputable def ec53842_1252_1_20321 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_225 (ec53842_1252_1_20262 s p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

@[reducible] noncomputable def ec53842_1252_1_20327 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec53842_1252_1_464) :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_841 (ec53842_1252_1_19953 s B) (ec53842_1252_1_20073 s B)

@[reducible] noncomputable def ec53842_1252_1_20328 :
    Nat → Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 142750238123025875016552055780012) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 142750238123025875016552055780012) ec53842_1252_1_712) :=
  fun (c s : Nat) (p : Nat.Primes) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 142750238123025875016552055780012) ec53842_1252_1_712 (ec53842_1252_1_20223 c s p) ec53842_1252_1_5606

@[reducible] noncomputable def ec53842_1252_1_20330 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1080891692628018462732) ec53842_1252_1_1099 (ec53842_1252_1_20257 s B)

@[reducible] noncomputable def ec53842_1252_1_20331 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 311537811512089657728718793760513196052) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 311537811512089657728718793760513196052) ec53842_1252_1_846) :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_1108 (ec53842_1252_1_19968 s B) (ec53842_1252_1_20074 s B)

@[reducible] noncomputable def ec53842_1252_1_20333 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 87150978765690771357622953620276300) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 87150978765690771357622953620276300) ec53842_1252_1_1600) :=
  fun (s : Nat) (p : Nat.Primes) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 87150978765690771357622953620276300) ec53842_1252_1_1600 (ec53842_1252_1_20198 s p) (ec53842_1252_1_13216 s)

@[reducible] noncomputable def ec53842_1252_1_20340 :
    Nat → Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1773580496000225252146077836982722630556514133200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_1722) :=
  fun (k s : Nat) (p : Nat.Primes) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_1722 (ec53842_1252_1_11872 s) (ec53842_1252_1_20206 k s p)

@[reducible] noncomputable def ec53842_1252_1_20349 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4352132950612665029178174806400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4352132950612665029178174806400) ec53842_1252_1_1121) :=
  fun (s : Nat) (p : Nat.Primes) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4352132950612665029178174806400) ec53842_1252_1_1121 ec53842_1252_1_2813 (ec53842_1252_1_20258 s p)

@[reducible] noncomputable def ec53842_1252_1_20351 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 186722937097108572650602508) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 186722937097108572650602508) ec53842_1252_1_705) :=
  fun (s : Nat) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 186722937097108572650602508) ec53842_1252_1_705 (ec53842_1252_1_19754 B) (ec53842_1252_1_20207 s B)

@[reducible] noncomputable def ec53842_1252_1_20355 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec53842_1252_1_464) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_841 (ec53842_1252_1_20039 s p) (ec53842_1252_1_20057 s p)

@[reducible] noncomputable def ec53842_1252_1_20357 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 136) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 136) ec53842_1252_1_1300) :=
  fun (s : Nat) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 136) ec53842_1252_1_1300 (ec53842_1252_1_12153 s) (ec53842_1252_1_20226 s B)

@[reducible] noncomputable def ec53842_1252_1_20360 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36) ec53842_1252_1_189) :=
  fun (s : Nat) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 36) ec53842_1252_1_189 (ec53842_1252_1_12288 s) (ec53842_1252_1_20220 s B)

@[reducible] noncomputable def ec53842_1252_1_20363 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_1285 (ec53842_1252_1_20327 s B)

@[reducible] noncomputable def ec53842_1252_1_20364 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 176) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 176) ec53842_1252_1_128) :=
  fun (s : Nat) (p : Nat.Primes) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 176) ec53842_1252_1_128 (ec53842_1252_1_13028 s) (ec53842_1252_1_20243 s p)

@[reducible] noncomputable def ec53842_1252_1_20365 :
    Nat → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 332124457259796103210141292332005772000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 332124457259796103210141292332005772000) ec53842_1252_1_2023) :=
  fun (k s : Nat) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 332124457259796103210141292332005772000) ec53842_1252_1_2023 (ec53842_1252_1_11895 k) (ec53842_1252_1_20238 s B)

@[reducible] noncomputable def ec53842_1252_1_20368 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1951035452224365405039452209157621699911154500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1951035452224365405039452209157621699911154500) ec53842_1252_1_1115) :=
  fun (s : Nat) (p : Nat.Primes) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1951035452224365405039452209157621699911154500) ec53842_1252_1_1115 (ec53842_1252_1_12512 s) (ec53842_1252_1_20261 s p)

@[reducible] noncomputable def ec53842_1252_1_20374 :
    Nat → Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 13611192907819111256651340604668876161527200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13611192907819111256651340604668876161527200) ec53842_1252_1_1145) :=
  fun (k s : Nat) (p : Nat.Primes) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 13611192907819111256651340604668876161527200) ec53842_1252_1_1145 (ec53842_1252_1_11907 s) (ec53842_1252_1_20253 k s p)

@[reducible] noncomputable def ec53842_1252_1_20376 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 104) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 104) ec53842_1252_1_837) :=
  fun (s : Nat) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 104) ec53842_1252_1_837 (ec53842_1252_1_20054 s B) (ec53842_1252_1_19976 s B)

@[reducible] noncomputable def ec53842_1252_1_20377 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec53842_1252_1_62) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_539 (ec53842_1252_1_12324 s) (ec53842_1252_1_20321 s p)

@[reducible] noncomputable def ec53842_1252_1_20379 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 311537811512089657728718793760513196052) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 311537811512089657728718793760513196052) ec53842_1252_1_1091) :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_1427 (ec53842_1252_1_12175 s) (ec53842_1252_1_20331 s B)

@[reducible] noncomputable def ec53842_1252_1_20380 :
    Nat → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 332124457259796103210141292332006181200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 332124457259796103210141292332006181200) ec53842_1252_1_2169) :=
  fun (k s : Nat) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 332124457259796103210141292332006181200) ec53842_1252_1_2169 (ec53842_1252_1_19811 s B) (ec53842_1252_1_20209 k s B)

@[reducible] noncomputable def ec53842_1252_1_20381 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec53842_1252_1_62) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_539 (ec53842_1252_1_20052 s p) (ec53842_1252_1_20097 s p)

@[reducible] noncomputable def ec53842_1252_1_20383 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 186722937097108572650602508) ec53842_1252_1_1225 (ec53842_1252_1_20351 s B)

@[reducible] noncomputable def ec53842_1252_1_20386 :
    Nat → Nat → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6247538564456075083043115016763868285252403200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6247538564456075083043115016763868285252403200) ec53842_1252_1_3171) :=
  fun (c k s : Nat) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6247538564456075083043115016763868285252403200) ec53842_1252_1_3171 (ec53842_1252_1_19811 s B) (ec53842_1252_1_20230 c k s B)

@[reducible] noncomputable def ec53842_1252_1_20389 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20763508359450288047528906652204634295600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20763508359450288047528906652204634295600) ec53842_1252_1_168) :=
  fun (s : Nat) (p : Nat.Primes) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20763508359450288047528906652204634295600) ec53842_1252_1_168 (ec53842_1252_1_11914 s) (ec53842_1252_1_20298 s p)

@[reducible] noncomputable def ec53842_1252_1_20390 :
    Nat → Nat → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 190658605344196358897279427811492541235300) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 190658605344196358897279427811492541235300) ec53842_1252_1_2491) :=
  fun (c k s : Nat) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 190658605344196358897279427811492541235300) ec53842_1252_1_2491 (ec53842_1252_1_19811 s B) (ec53842_1252_1_20232 c k s B)

@[reducible] noncomputable def ec53842_1252_1_20392 :
    Nat → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3600127704648171500445806374896543088) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3600127704648171500445806374896543088) ec53842_1252_1_2927) :=
  fun (k s : Nat) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3600127704648171500445806374896543088) ec53842_1252_1_2927 (ec53842_1252_1_12324 s) (ec53842_1252_1_20301 k s B)

@[reducible] noncomputable def ec53842_1252_1_20393 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4642394470355423590391713103880) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4642394470355423590391713103880) ec53842_1252_1_487) :=
  fun (s : Nat) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4642394470355423590391713103880) ec53842_1252_1_487 (ec53842_1252_1_19953 s B) (ec53842_1252_1_20146 s B)

@[reducible] noncomputable def ec53842_1252_1_20394 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4456456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) ec53842_1252_1_353) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_716 (ec53842_1252_1_20105 s p) (ec53842_1252_1_20115 s p)

@[reducible] noncomputable def ec53842_1252_1_20396 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec53842_1252_1_519) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_13146 s (ec53842_1252_1_20381 s p)

@[reducible] noncomputable def ec53842_1252_1_20397 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4352132950612665029178174806400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4352132950612665029178174806400) ec53842_1252_1_1721) :=
  fun (s : Nat) (p : Nat.Primes) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4352132950612665029178174806400) ec53842_1252_1_1721 ec53842_1252_1_3009 (ec53842_1252_1_20349 s p)

@[reducible] noncomputable def ec53842_1252_1_20401 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_1026 (ec53842_1252_1_20394 s p)

@[reducible] noncomputable def ec53842_1252_1_20402 :
    Nat → Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 142750238123025875016552055780012) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 142750238123025875016552055780012) ec53842_1252_1_1210) :=
  fun (c s : Nat) (p : Nat.Primes) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 142750238123025875016552055780012) ec53842_1252_1_1210 (ec53842_1252_1_344 c) (ec53842_1252_1_20328 c s p)

@[reducible] noncomputable def ec53842_1252_1_20404 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec53842_1252_1_519) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_684 (ec53842_1252_1_20061 s p) (ec53842_1252_1_20191 s p)

@[reducible] noncomputable def ec53842_1252_1_20407 :
    Nat → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 332124457259796103210141292332005772000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 332124457259796103210141292332005772000) ec53842_1252_1_2315) :=
  fun (k s : Nat) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 332124457259796103210141292332005772000) ec53842_1252_1_2315 (ec53842_1252_1_12169 k) (ec53842_1252_1_20365 k s B)

@[reducible] noncomputable def ec53842_1252_1_20408 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36) ec53842_1252_1_381) :=
  fun (s : Nat) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 36) ec53842_1252_1_381 (ec53842_1252_1_11923 s) (ec53842_1252_1_20360 s B)

@[reducible] noncomputable def ec53842_1252_1_20410 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_1195 (ec53842_1252_1_20396 s p)

@[reducible] noncomputable def ec53842_1252_1_20413 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4642394470355423590391717560324) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4642394470355423590391717560324) ec53842_1252_1_372) :=
  fun (s : Nat) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4642394470355423590391717560324) ec53842_1252_1_372 (ec53842_1252_1_20054 s B) (ec53842_1252_1_20156 s B)

@[reducible] noncomputable def ec53842_1252_1_20425 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec53842_1252_1_519) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_684 (ec53842_1252_1_19973 s p) (ec53842_1252_1_20252 s p)

@[reducible] noncomputable def ec53842_1252_1_20428 :
    Nat → Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1267650598173055508220557280457523300) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1267650598173055508220557280457523300) ec53842_1252_1_462) :=
  fun (c s : Nat) (p : Nat.Primes) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1267650598173055508220557280457523300) ec53842_1252_1_462 (ec53842_1252_1_20369 c s p) ec53842_1252_1_4443

@[reducible] noncomputable def ec53842_1252_1_20429 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 136) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 136) ec53842_1252_1_1544) :=
  fun (s : Nat) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 136) ec53842_1252_1_1544 (ec53842_1252_1_12216 s) (ec53842_1252_1_20357 s B)

@[reducible] noncomputable def ec53842_1252_1_20433 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_1195 (ec53842_1252_1_20404 s p)

@[reducible] noncomputable def ec53842_1252_1_20434 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_1195 (ec53842_1252_1_20425 s p)

@[reducible] noncomputable def ec53842_1252_1_20436 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32) ec53842_1252_1_823) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_1252 (ec53842_1252_1_20096 s p) (ec53842_1252_1_20203 s p)

@[reducible] noncomputable def ec53842_1252_1_20437 :
    Nat → Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1951035452224365405039452209157621699911154500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1951035452224365405039452209157621699911154500) ec53842_1252_1_1790) :=
  fun (c s : Nat) (p : Nat.Primes) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1951035452224365405039452209157621699911154500) ec53842_1252_1_1790 (ec53842_1252_1_6461 c) (ec53842_1252_1_20368 s p)

@[reducible] noncomputable def ec53842_1252_1_20442 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4642394470355423590391713103880) ec53842_1252_1_743 (ec53842_1252_1_20393 s B)

@[reducible] noncomputable def ec53842_1252_1_20446 :
    Nat → Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 13611192907819111256651340604668876161527200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13611192907819111256651340604668876161527200) ec53842_1252_1_1374) :=
  fun (k s : Nat) (p : Nat.Primes) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 13611192907819111256651340604668876161527200) ec53842_1252_1_1374 (ec53842_1252_1_12324 s) (ec53842_1252_1_20374 k s p)

@[reducible] noncomputable def ec53842_1252_1_20453 :
    Nat → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 332124457259796103210141292332006181200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 332124457259796103210141292332006181200) ec53842_1252_1_2373) :=
  fun (k s : Nat) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 332124457259796103210141292332006181200) ec53842_1252_1_2373 (ec53842_1252_1_12419 s) (ec53842_1252_1_20380 k s B)

@[reducible] noncomputable def ec53842_1252_1_20454 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20763508359450288047528906652204634295600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20763508359450288047528906652204634295600) ec53842_1252_1_459) :=
  fun (s : Nat) (p : Nat.Primes) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20763508359450288047528906652204634295600) ec53842_1252_1_459 ec53842_1252_1_576 (ec53842_1252_1_20389 s p)

@[reducible] noncomputable def ec53842_1252_1_20467 :
    Nat → Nat → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 190658605344196358897279427811492541235300) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 190658605344196358897279427811492541235300) ec53842_1252_1_2705) :=
  fun (c k s : Nat) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 190658605344196358897279427811492541235300) ec53842_1252_1_2705 (ec53842_1252_1_12419 s) (ec53842_1252_1_20390 c k s B)

@[reducible] noncomputable def ec53842_1252_1_20472 :
    Nat → Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2176066475306332514589087402000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2176066475306332514589087402000) ec53842_1252_1_2640) :=
  fun (k s : Nat) (p : Nat.Primes) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2176066475306332514589087402000) ec53842_1252_1_2640 (ec53842_1252_1_20019 s p) (ec53842_1252_1_20273 k s p)

@[reducible] noncomputable def ec53842_1252_1_20473 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4642394470355423590391717560324) ec53842_1252_1_763 (ec53842_1252_1_20413 s B)

@[reducible] noncomputable def ec53842_1252_1_20475 :
    Nat → Nat → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6247538564456075083043115016763868285252403200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6247538564456075083043115016763868285252403200) ec53842_1252_1_3522) :=
  fun (c k s : Nat) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6247538564456075083043115016763868285252403200) ec53842_1252_1_3522 (ec53842_1252_1_12419 s) (ec53842_1252_1_20386 c k s B)

@[reducible] noncomputable def ec53842_1252_1_20479 :
    Nat → Nat → Nat.Primes → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 70837317968069817968623628) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 70837317968069817968623628) ec53842_1252_1_233) :=
  fun (c s : Nat) (p : Nat.Primes) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 70837317968069817968623628) ec53842_1252_1_233 (ec53842_1252_1_20409 c s p B) ec53842_1252_1_1373

@[reducible] noncomputable def ec53842_1252_1_20483 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 311537811512089657728718793760513196052) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 311537811512089657728718793760513196052) ec53842_1252_1_1955) :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_2265 (ec53842_1252_1_20078 s B) (ec53842_1252_1_20310 s B)

@[reducible] noncomputable def ec53842_1252_1_20485 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec53842_1252_1_647) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_1143 (ec53842_1252_1_19986 s p) (ec53842_1252_1_20355 s p)

@[reducible] noncomputable def ec53842_1252_1_20489 :
    Nat → Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1773580496000225252146077836982722630556514133200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_1985) :=
  fun (k s : Nat) (p : Nat.Primes) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_1985 (ec53842_1252_1_19923 s p) (ec53842_1252_1_20340 k s p)

@[reducible] noncomputable def ec53842_1252_1_20492 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4352132950612665029178174806400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4352132950612665029178174806400) ec53842_1252_1_1908) :=
  fun (s : Nat) (p : Nat.Primes) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4352132950612665029178174806400) ec53842_1252_1_1908 (ec53842_1252_1_12098 s) (ec53842_1252_1_20397 s p)

@[reducible] noncomputable def ec53842_1252_1_20499 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36) ec53842_1252_1_811) :=
  fun (s : Nat) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 36) ec53842_1252_1_811 (ec53842_1252_1_11868 s) (ec53842_1252_1_20408 s B)

@[reducible] noncomputable def ec53842_1252_1_20501 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_1684 (ec53842_1252_1_20485 s p)

@[reducible] noncomputable def ec53842_1252_1_20505 :
    Nat → Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1267650598173055508220557280457523300) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1267650598173055508220557280457523300) ec53842_1252_1_778) :=
  fun (c s : Nat) (p : Nat.Primes) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1267650598173055508220557280457523300) ec53842_1252_1_778 (ec53842_1252_1_614 c) (ec53842_1252_1_20428 c s p)

@[reducible] noncomputable def ec53842_1252_1_20514 :
    Nat → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 311537811512089657728718793760513196052) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 311537811512089657728718793760513196052) ec53842_1252_1_2205) :=
  fun (k s : Nat) (B : Real) ↦ ec53842_1252_1_11985 k (ec53842_1252_1_20483 s B)

@[reducible] noncomputable def ec53842_1252_1_20516 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4980740) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4980740) ec53842_1252_1_762) :=
  fun (s : Nat) (p : Nat.Primes) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4980740) ec53842_1252_1_762 (ec53842_1252_1_20105 s p) (ec53842_1252_1_20285 s p)

@[reducible] noncomputable def ec53842_1252_1_20517 :
    Nat → Nat → Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1951035452224365405039452209157621699911154500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1951035452224365405039452209157621699911154500) ec53842_1252_1_1848) :=
  fun (c k s : Nat) (p : Nat.Primes) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1951035452224365405039452209157621699911154500) ec53842_1252_1_1848 (ec53842_1252_1_11895 k) (ec53842_1252_1_20437 c s p)

@[reducible] noncomputable def ec53842_1252_1_20520 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 311537811512089657728718793760513196052) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 311537811512089657728718793760513196052) ec53842_1252_1_1606) :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_1948 (ec53842_1252_1_19956 s B) (ec53842_1252_1_20379 s B)

@[reducible] noncomputable def ec53842_1252_1_20526 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20763508359450288047528906652204634295600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20763508359450288047528906652204634295600) ec53842_1252_1_835) :=
  fun (s : Nat) (p : Nat.Primes) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20763508359450288047528906652204634295600) ec53842_1252_1_835 (ec53842_1252_1_12166 s) (ec53842_1252_1_20454 s p)

@[reducible] noncomputable def ec53842_1252_1_20527 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 87150978765690771357622953620276300) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 87150978765690771357622953620276300) ec53842_1252_1_2016) :=
  fun (s : Nat) (p : Nat.Primes) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 87150978765690771357622953620276300) ec53842_1252_1_2016 (ec53842_1252_1_20099 s p) (ec53842_1252_1_20333 s p)

@[reducible] noncomputable def ec53842_1252_1_20528 :
    Nat → Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2176066475306332514589087402000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2176066475306332514589087402000) ec53842_1252_1_2793) :=
  fun (k s : Nat) (p : Nat.Primes) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2176066475306332514589087402000) ec53842_1252_1_2793 (ec53842_1252_1_11878 s) (ec53842_1252_1_20472 k s p)

@[reducible] noncomputable def ec53842_1252_1_20530 :
    Nat → Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1773580496000225252146077836982722630556514133200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_2336) :=
  fun (k s : Nat) (p : Nat.Primes) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_2336 (ec53842_1252_1_12021 s) (ec53842_1252_1_20489 k s p)

@[reducible] noncomputable def ec53842_1252_1_20534 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4980740) ec53842_1252_1_1276 (ec53842_1252_1_20516 s p)

@[reducible] noncomputable def ec53842_1252_1_20535 :
    Nat → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 311537811512089657728718793760513196052) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 311537811512089657728718793760513196052) ec53842_1252_1_2498) :=
  fun (k s : Nat) (B : Real) ↦ ec53842_1252_1_2628 (ec53842_1252_1_11923 s) (ec53842_1252_1_20514 k s B)

@[reducible] noncomputable def ec53842_1252_1_20536 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4352132950612665029178174806400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4352132950612665029178174806400) ec53842_1252_1_2185) :=
  fun (s : Nat) (p : Nat.Primes) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4352132950612665029178174806400) ec53842_1252_1_2185 (ec53842_1252_1_12082 s) (ec53842_1252_1_20492 s p)

@[reducible] noncomputable def ec53842_1252_1_20542 :
    Nat → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 332124457259796103210141292332005772000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 332124457259796103210141292332005772000) ec53842_1252_1_2537) :=
  fun (k s : Nat) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 332124457259796103210141292332005772000) ec53842_1252_1_2537 (ec53842_1252_1_19920 s B) (ec53842_1252_1_20407 k s B)

@[reducible] noncomputable def ec53842_1252_1_20548 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 136) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 136) ec53842_1252_1_2029) :=
  fun (s : Nat) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 136) ec53842_1252_1_2029 (ec53842_1252_1_19956 s B) (ec53842_1252_1_20429 s B)

@[reducible] noncomputable def ec53842_1252_1_20549 :
    Nat → Nat → Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1951035452224365405039452209157621699911154500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1951035452224365405039452209157621699911154500) ec53842_1252_1_2178) :=
  fun (c k s : Nat) (p : Nat.Primes) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1951035452224365405039452209157621699911154500) ec53842_1252_1_2178 (ec53842_1252_1_12169 k) (ec53842_1252_1_20517 c k s p)

@[reducible] noncomputable def ec53842_1252_1_20550 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2176066475306332514589087402400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2176066475306332514589087402400) ec53842_1252_1_1024) :=
  fun (s : Nat) (p : Nat.Primes) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2176066475306332514589087402400) ec53842_1252_1_1024 (ec53842_1252_1_20265 s p) (ec53842_1252_1_20284 s p)

@[reducible] noncomputable def ec53842_1252_1_20551 :
    Nat → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3600127704648171500445806374896543088) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3600127704648171500445806374896543088) ec53842_1252_1_3253) :=
  fun (k s : Nat) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3600127704648171500445806374896543088) ec53842_1252_1_3253 (ec53842_1252_1_20054 s B) (ec53842_1252_1_20392 k s B)

@[reducible] noncomputable def ec53842_1252_1_20552 :
    Nat → Nat → Nat → Nat.Primes → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 190658605344196358897279427811492541235300) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 190658605344196358897279427811492541235300) ec53842_1252_1_2853) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 190658605344196358897279427811492541235300) ec53842_1252_1_2853 (ec53842_1252_1_19857 p) (ec53842_1252_1_20467 c k s B)

@[reducible] noncomputable def ec53842_1252_1_20555 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 311537811512089657728718793760513196052) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 311537811512089657728718793760513196052) ec53842_1252_1_1955) :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_2265 (ec53842_1252_1_19811 s B) (ec53842_1252_1_20520 s B)

@[reducible] noncomputable def ec53842_1252_1_20556 :
    Nat → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 311537811512089657728718793760513196052) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 311537811512089657728718793760513196052) ec53842_1252_1_2596) :=
  fun (k s : Nat) (B : Real) ↦ ec53842_1252_1_2874 (ec53842_1252_1_12169 k) (ec53842_1252_1_20535 k s B)

@[reducible] noncomputable def ec53842_1252_1_20557 :
    Nat → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 332124457259796103210141292332006181200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 332124457259796103210141292332006181200) ec53842_1252_1_2707) :=
  fun (k s : Nat) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 332124457259796103210141292332006181200) ec53842_1252_1_2707 (ec53842_1252_1_19920 s B) (ec53842_1252_1_20453 k s B)

@[reducible] noncomputable def ec53842_1252_1_20558 :
    Nat → Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 13611192907819111256651340604668876161527200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13611192907819111256651340604668876161527200) ec53842_1252_1_2013) :=
  fun (k s : Nat) (p : Nat.Primes) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 13611192907819111256651340604668876161527200) ec53842_1252_1_2013 (ec53842_1252_1_19973 s p) (ec53842_1252_1_20446 k s p)

@[reducible] noncomputable def ec53842_1252_1_20559 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 176) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 176) ec53842_1252_1_376) :=
  fun (s : Nat) (p : Nat.Primes) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 176) ec53842_1252_1_376 (ec53842_1252_1_20198 s p) (ec53842_1252_1_20364 s p)

@[reducible] noncomputable def ec53842_1252_1_20560 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec53842_1252_1_519) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_684 (ec53842_1252_1_20198 s p) (ec53842_1252_1_20377 s p)

@[reducible] noncomputable def ec53842_1252_1_20561 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32) ec53842_1252_1_1303) :=
  fun (s : Nat) (p : Nat.Primes) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 32) ec53842_1252_1_1303 (ec53842_1252_1_19973 s p) (ec53842_1252_1_20436 s p)

@[reducible] noncomputable def ec53842_1252_1_20564 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20763508359450288047528906652204634295600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20763508359450288047528906652204634295600) ec53842_1252_1_1255) :=
  fun (s : Nat) (p : Nat.Primes) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20763508359450288047528906652204634295600) ec53842_1252_1_1255 (ec53842_1252_1_12743 s) (ec53842_1252_1_20526 s p)

@[reducible] noncomputable def ec53842_1252_1_20567 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_1195 (ec53842_1252_1_20560 s p)

@[reducible] noncomputable def ec53842_1252_1_20573 :
    Nat → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 311537811512089657728718793760513196052) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 311537811512089657728718793760513196052) ec53842_1252_1_2205) :=
  fun (k s : Nat) (B : Real) ↦ ec53842_1252_1_11985 k (ec53842_1252_1_20555 s B)

@[reducible] noncomputable def ec53842_1252_1_20576 :
    Nat → Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4352132950612665029178174806400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4352132950612665029178174806400) ec53842_1252_1_2426) :=
  fun (k s : Nat) (p : Nat.Primes) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4352132950612665029178174806400) ec53842_1252_1_2426 (ec53842_1252_1_11895 k) (ec53842_1252_1_20536 s p)

@[reducible] noncomputable def ec53842_1252_1_20577 :
    Nat → Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1773580496000225252146077836982722630556514133200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_2413) :=
  fun (k s : Nat) (p : Nat.Primes) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_2413 (ec53842_1252_1_11895 k) (ec53842_1252_1_20530 k s p)

@[reducible] noncomputable def ec53842_1252_1_20579 :
    Nat → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 311537811512089657728718793760513196052) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 311537811512089657728718793760513196052) ec53842_1252_1_2868) :=
  fun (k s : Nat) (B : Real) ↦ ec53842_1252_1_3088 (ec53842_1252_1_11868 s) (ec53842_1252_1_20556 k s B)

@[reducible] noncomputable def ec53842_1252_1_20581 :
    Nat → Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 142750238123025875016552055780012) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 142750238123025875016552055780012) ec53842_1252_1_1723) :=
  fun (c s : Nat) (p : Nat.Primes) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 142750238123025875016552055780012) ec53842_1252_1_1723 (ec53842_1252_1_20174 s p) (ec53842_1252_1_20402 c s p)

@[reducible] noncomputable def ec53842_1252_1_20582 :
    Nat → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 332124457259796103210141292332005772000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 332124457259796103210141292332005772000) ec53842_1252_1_2602) :=
  fun (k s : Nat) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 332124457259796103210141292332005772000) ec53842_1252_1_2602 (ec53842_1252_1_12562 s) (ec53842_1252_1_20542 k s B)

@[reducible] noncomputable def ec53842_1252_1_20586 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2176066475306332514589087402400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2176066475306332514589087402400) ec53842_1252_1_1760) :=
  fun (s : Nat) (p : Nat.Primes) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2176066475306332514589087402400) ec53842_1252_1_1760 (ec53842_1252_1_12537 s) (ec53842_1252_1_20550 s p)

@[reducible] noncomputable def ec53842_1252_1_20587 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 136) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 136) ec53842_1252_1_2171) :=
  fun (s : Nat) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 136) ec53842_1252_1_2171 (ec53842_1252_1_12342 s) (ec53842_1252_1_20548 s B)

@[reducible] noncomputable def ec53842_1252_1_20588 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36) ec53842_1252_1_1182) :=
  fun (s : Nat) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 36) ec53842_1252_1_1182 (ec53842_1252_1_19956 s B) (ec53842_1252_1_20499 s B)

@[reducible] noncomputable def ec53842_1252_1_20589 :
    Nat → Nat → Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1951035452224365405039452209157621699911154500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1951035452224365405039452209157621699911154500) ec53842_1252_1_2432) :=
  fun (c k s : Nat) (p : Nat.Primes) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1951035452224365405039452209157621699911154500) ec53842_1252_1_2432 (ec53842_1252_1_11868 s) (ec53842_1252_1_20549 c k s p)

@[reducible] noncomputable def ec53842_1252_1_20590 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32) ec53842_1252_1_1441) :=
  fun (s : Nat) (p : Nat.Primes) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 32) ec53842_1252_1_1441 (ec53842_1252_1_12512 s) (ec53842_1252_1_20561 s p)

@[reducible] noncomputable def ec53842_1252_1_20591 :
    Nat → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 311537811512089657728718793760513196052) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 311537811512089657728718793760513196052) ec53842_1252_1_2498) :=
  fun (k s : Nat) (B : Real) ↦ ec53842_1252_1_2628 (ec53842_1252_1_12169 k) (ec53842_1252_1_20573 k s B)

@[reducible] noncomputable def ec53842_1252_1_20592 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20763508359450288047528906652204634295600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20763508359450288047528906652204634295600) ec53842_1252_1_1466) :=
  fun (s : Nat) (p : Nat.Primes) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20763508359450288047528906652204634295600) ec53842_1252_1_1466 (ec53842_1252_1_12135 s) (ec53842_1252_1_20564 s p)

@[reducible] noncomputable def ec53842_1252_1_20593 :
    Nat → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 332124457259796103210141292332006181200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 332124457259796103210141292332006181200) ec53842_1252_1_2784) :=
  fun (k s : Nat) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 332124457259796103210141292332006181200) ec53842_1252_1_2784 (ec53842_1252_1_12562 s) (ec53842_1252_1_20557 k s B)

@[reducible] noncomputable def ec53842_1252_1_20596 :
    Nat → Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2176066475306332514589087402000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2176066475306332514589087402000) ec53842_1252_1_3092) :=
  fun (k s : Nat) (p : Nat.Primes) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2176066475306332514589087402000) ec53842_1252_1_3092 (ec53842_1252_1_19943 p) (ec53842_1252_1_20528 k s p)

@[reducible] noncomputable def ec53842_1252_1_20597 :
    Nat → Nat → Nat.Primes → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 104) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 104) ec53842_1252_1_1242) :=
  fun (c s : Nat) (p : Nat.Primes) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 104) ec53842_1252_1_1242 (ec53842_1252_1_20336 c s p) (ec53842_1252_1_20376 s B)

@[reducible] noncomputable def ec53842_1252_1_20600 :
    Nat → Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1773580496000225252146077836982722630556514133200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_2581) :=
  fun (k s : Nat) (p : Nat.Primes) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_2581 (ec53842_1252_1_12169 k) (ec53842_1252_1_20577 k s p)

@[reducible] noncomputable def ec53842_1252_1_20602 :
    Nat → Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 142750238123025875016552055780012) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 142750238123025875016552055780012) ec53842_1252_1_1997) :=
  fun (c s : Nat) (p : Nat.Primes) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 142750238123025875016552055780012) ec53842_1252_1_1997 (ec53842_1252_1_614 c) (ec53842_1252_1_20581 c s p)

@[reducible] noncomputable def ec53842_1252_1_20603 :
    Nat → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 311537811512089657728718793760513196052) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 311537811512089657728718793760513196052) ec53842_1252_1_2596) :=
  fun (k s : Nat) (B : Real) ↦ ec53842_1252_1_2874 (ec53842_1252_1_12342 s) (ec53842_1252_1_20591 k s B)

@[reducible] noncomputable def ec53842_1252_1_20606 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2176066475306332514589087402400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2176066475306332514589087402400) ec53842_1252_1_1987) :=
  fun (s : Nat) (p : Nat.Primes) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2176066475306332514589087402400) ec53842_1252_1_1987 (ec53842_1252_1_12082 s) (ec53842_1252_1_20586 s p)

@[reducible] noncomputable def ec53842_1252_1_20608 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20763508359450288047528906652204634295600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20763508359450288047528906652204634295600) ec53842_1252_1_1883) :=
  fun (s : Nat) (p : Nat.Primes) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20763508359450288047528906652204634295600) ec53842_1252_1_1883 ec53842_1252_1_2813 (ec53842_1252_1_20592 s p)

@[reducible] noncomputable def ec53842_1252_1_20609 :
    Nat → Nat → Nat → Nat.Primes → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3310089766545638466850400064921246918579400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3310089766545638466850400064921246918579400) ec53842_1252_1_3541) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3310089766545638466850400064921246918579400) ec53842_1252_1_3541 (ec53842_1252_1_20409 c s p B) (ec53842_1252_1_20303 k s B)

@[reducible] noncomputable def ec53842_1252_1_20610 :
    Nat → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3600127704648171500445806374896543088) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3600127704648171500445806374896543088) ec53842_1252_1_3526) :=
  fun (k s : Nat) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3600127704648171500445806374896543088) ec53842_1252_1_3526 (ec53842_1252_1_20001 s B) (ec53842_1252_1_20551 k s B)

@[reducible] noncomputable def ec53842_1252_1_20612 :
    Nat → Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 13611192907819111256651340604668876161527200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13611192907819111256651340604668876161527200) ec53842_1252_1_2187) :=
  fun (k s : Nat) (p : Nat.Primes) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 13611192907819111256651340604668876161527200) ec53842_1252_1_2187 (ec53842_1252_1_19923 s p) (ec53842_1252_1_20558 k s p)

@[reducible] noncomputable def ec53842_1252_1_20615 :
    Nat → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 311537811512089657728718793760513196052) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 311537811512089657728718793760513196052) ec53842_1252_1_3027) :=
  fun (k s : Nat) (B : Real) ↦ ec53842_1252_1_3262 (ec53842_1252_1_19906 s B) (ec53842_1252_1_20579 k s B)

@[reducible] noncomputable def ec53842_1252_1_20616 :
    Nat → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 311537811512089657728718793760513196052) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 311537811512089657728718793760513196052) ec53842_1252_1_2868) :=
  fun (k s : Nat) (B : Real) ↦ ec53842_1252_1_3088 (ec53842_1252_1_11878 s) (ec53842_1252_1_20603 k s B)

@[reducible] noncomputable def ec53842_1252_1_20617 :
    Nat → Nat → Nat.Primes → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 70837317968069817968623628) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 70837317968069817968623628) ec53842_1252_1_352) :=
  fun (c s : Nat) (p : Nat.Primes) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 70837317968069817968623628) ec53842_1252_1_352 (ec53842_1252_1_20259 c s p) (ec53842_1252_1_20479 c s p B)

@[reducible] noncomputable def ec53842_1252_1_20618 :
    Nat → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 332124457259796103210141292332005772000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 332124457259796103210141292332005772000) ec53842_1252_1_2812) :=
  fun (k s : Nat) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 332124457259796103210141292332005772000) ec53842_1252_1_2812 (ec53842_1252_1_19837 s B) (ec53842_1252_1_20582 k s B)

@[reducible] noncomputable def ec53842_1252_1_20619 :
    Nat → Nat → Nat → Nat.Primes → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 190658605344196358897279427811492541235300) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 190658605344196358897279427811492541235300) ec53842_1252_1_2946) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 190658605344196358897279427811492541235300) ec53842_1252_1_2946 (ec53842_1252_1_20019 s p) (ec53842_1252_1_20552 c k s p B)

@[reducible] noncomputable def ec53842_1252_1_20620 :
    Nat → Nat → Nat.Primes → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 104) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 104) ec53842_1252_1_1420) :=
  fun (c s : Nat) (p : Nat.Primes) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 104) ec53842_1252_1_1420 (ec53842_1252_1_12288 s) (ec53842_1252_1_20597 c s p B)

@[reducible] noncomputable def ec53842_1252_1_20621 :
    Nat → Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2176066475306332514589087402000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2176066475306332514589087402000) ec53842_1252_1_3239) :=
  fun (k s : Nat) (p : Nat.Primes) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2176066475306332514589087402000) ec53842_1252_1_3239 (ec53842_1252_1_12098 s) (ec53842_1252_1_20596 k s p)

@[reducible] noncomputable def ec53842_1252_1_20622 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36) ec53842_1252_1_1509) :=
  fun (s : Nat) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 36) ec53842_1252_1_1509 (ec53842_1252_1_19811 s B) (ec53842_1252_1_20588 s B)

@[reducible] noncomputable def ec53842_1252_1_20625 :
    Nat → Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1773580496000225252146077836982722630556514133200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_2820) :=
  fun (k s : Nat) (p : Nat.Primes) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_2820 (ec53842_1252_1_11878 s) (ec53842_1252_1_20600 k s p)

@[reducible] noncomputable def ec53842_1252_1_20627 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 87150978765690771357622953620276300) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 87150978765690771357622953620276300) ec53842_1252_1_2284) :=
  fun (s : Nat) (p : Nat.Primes) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 87150978765690771357622953620276300) ec53842_1252_1_2284 (ec53842_1252_1_20185 s p) (ec53842_1252_1_20527 s p)

@[reducible] noncomputable def ec53842_1252_1_20628 :
    Nat → Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 142750238123025875016552055780012) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 142750238123025875016552055780012) ec53842_1252_1_2162) :=
  fun (c s : Nat) (p : Nat.Primes) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 142750238123025875016552055780012) ec53842_1252_1_2162 (ec53842_1252_1_4353 c) (ec53842_1252_1_20602 c s p)

@[reducible] noncomputable def ec53842_1252_1_20630 :
    Nat → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 332124457259796103210141292332006181200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 332124457259796103210141292332006181200) ec53842_1252_1_3057) :=
  fun (k s : Nat) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 332124457259796103210141292332006181200) ec53842_1252_1_3057 (ec53842_1252_1_19837 s B) (ec53842_1252_1_20593 k s B)

@[reducible] noncomputable def ec53842_1252_1_20632 :
    Nat → Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (k s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2176066475306332514589087402000) ec53842_1252_1_3474 (ec53842_1252_1_20621 k s p)

@[reducible] noncomputable def ec53842_1252_1_20633 :
    Nat → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 311537811512089657728718793760513196052) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 311537811512089657728718793760513196052) ec53842_1252_1_3027) :=
  fun (k s : Nat) (B : Real) ↦ ec53842_1252_1_3262 (ec53842_1252_1_12272 s) (ec53842_1252_1_20616 k s B)

@[reducible] noncomputable def ec53842_1252_1_20636 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2176066475306332514589087402400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2176066475306332514589087402400) ec53842_1252_1_2287) :=
  fun (s : Nat) (p : Nat.Primes) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2176066475306332514589087402400) ec53842_1252_1_2287 (ec53842_1252_1_12299 s) (ec53842_1252_1_20606 s p)

@[reducible] noncomputable def ec53842_1252_1_20637 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 176) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 176) ec53842_1252_1_637) :=
  fun (s : Nat) (p : Nat.Primes) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 176) ec53842_1252_1_637 (ec53842_1252_1_20099 s p) (ec53842_1252_1_20559 s p)

@[reducible] noncomputable def ec53842_1252_1_20640 :
    Nat → Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4352132950612665029178174806400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4352132950612665029178174806400) ec53842_1252_1_2580) :=
  fun (k s : Nat) (p : Nat.Primes) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4352132950612665029178174806400) ec53842_1252_1_2580 (ec53842_1252_1_20065 s p) (ec53842_1252_1_20576 k s p)

@[reducible] noncomputable def ec53842_1252_1_20643 :
    Nat → Nat → Nat → Nat.Primes → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1951035452224365405039452209157621699911154500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1951035452224365405039452209157621699911154500) ec53842_1252_1_2573) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1951035452224365405039452209157621699911154500) ec53842_1252_1_2573 (ec53842_1252_1_19984 s B) (ec53842_1252_1_20589 c k s p)

@[reducible] noncomputable def ec53842_1252_1_20647 :
    Nat → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3600127704648171500445806374896543088) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3600127704648171500445806374896543088) ec53842_1252_1_3666) :=
  fun (k s : Nat) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3600127704648171500445806374896543088) ec53842_1252_1_3666 (ec53842_1252_1_12526 s) (ec53842_1252_1_20610 k s B)

@[reducible] noncomputable def ec53842_1252_1_20654 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32) ec53842_1252_1_2017) :=
  fun (s : Nat) (p : Nat.Primes) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 32) ec53842_1252_1_2017 (ec53842_1252_1_19923 s p) (ec53842_1252_1_20590 s p)

@[reducible] noncomputable def ec53842_1252_1_20656 :
    Nat → Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1267650598173055508220557280457523300) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1267650598173055508220557280457523300) ec53842_1252_1_1103) :=
  fun (c s : Nat) (p : Nat.Primes) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1267650598173055508220557280457523300) ec53842_1252_1_1103 (ec53842_1252_1_20343 s p) (ec53842_1252_1_20505 c s p)

@[reducible] noncomputable def ec53842_1252_1_20659 :
    Nat → Nat → Nat.Primes → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 104) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 104) ec53842_1252_1_2077) :=
  fun (c s : Nat) (p : Nat.Primes) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 104) ec53842_1252_1_2077 (ec53842_1252_1_11923 s) (ec53842_1252_1_20620 c s p B)

@[reducible] noncomputable def ec53842_1252_1_20660 :
    Nat → Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1773580496000225252146077836982722630556514133200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_2984) :=
  fun (k s : Nat) (p : Nat.Primes) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_2984 (ec53842_1252_1_12080 s) (ec53842_1252_1_20625 k s p)

@[reducible] noncomputable def ec53842_1252_1_20661 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36) ec53842_1252_1_1961) :=
  fun (s : Nat) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 36) ec53842_1252_1_1961 (ec53842_1252_1_12342 s) (ec53842_1252_1_20622 s B)

@[reducible] noncomputable def ec53842_1252_1_20662 :
    Nat → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 311537811512089657728718793760513196052) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 311537811512089657728718793760513196052) ec53842_1252_1_3268) :=
  fun (k s : Nat) (B : Real) ↦ ec53842_1252_1_3415 (ec53842_1252_1_12288 s) (ec53842_1252_1_20633 k s B)

@[reducible] noncomputable def ec53842_1252_1_20666 :
    Nat → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 332124457259796103210141292332006181200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 332124457259796103210141292332006181200) ec53842_1252_1_3175) :=
  fun (k s : Nat) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 332124457259796103210141292332006181200) ec53842_1252_1_3175 (ec53842_1252_1_12272 s) (ec53842_1252_1_20630 k s B)

@[reducible] noncomputable def ec53842_1252_1_20668 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 136) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 136) ec53842_1252_1_2553) :=
  fun (s : Nat) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 136) ec53842_1252_1_2553 (ec53842_1252_1_20153 s B) (ec53842_1252_1_20587 s B)

@[reducible] noncomputable def ec53842_1252_1_20670 :
    Nat → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 311537811512089657728718793760513196052) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 311537811512089657728718793760513196052) ec53842_1252_1_3268) :=
  fun (k s : Nat) (B : Real) ↦ ec53842_1252_1_3415 (ec53842_1252_1_19968 s B) (ec53842_1252_1_20615 k s B)

@[reducible] noncomputable def ec53842_1252_1_20672 :
    Nat → Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1267650598173055508220557280457523300) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1267650598173055508220557280457523300) ec53842_1252_1_1411) :=
  fun (c s : Nat) (p : Nat.Primes) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1267650598173055508220557280457523300) ec53842_1252_1_1411 (ec53842_1252_1_4661 c) (ec53842_1252_1_20656 c s p)

@[reducible] noncomputable def ec53842_1252_1_20673 :
    Nat → Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4352132950612665029178174806400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4352132950612665029178174806400) ec53842_1252_1_2797) :=
  fun (k s : Nat) (p : Nat.Primes) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4352132950612665029178174806400) ec53842_1252_1_2797 (ec53842_1252_1_12169 k) (ec53842_1252_1_20640 k s p)

@[reducible] noncomputable def ec53842_1252_1_20674 :
    Nat → Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 142750238123025875016552055780012) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 142750238123025875016552055780012) ec53842_1252_1_2505) :=
  fun (c s : Nat) (p : Nat.Primes) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 142750238123025875016552055780012) ec53842_1252_1_2505 (ec53842_1252_1_19857 p) (ec53842_1252_1_20628 c s p)

@[reducible] noncomputable def ec53842_1252_1_20675 :
    Nat → Nat → Nat.Primes → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 104) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 104) ec53842_1252_1_2282) :=
  fun (c s : Nat) (p : Nat.Primes) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 104) ec53842_1252_1_2282 (ec53842_1252_1_11868 s) (ec53842_1252_1_20659 c s p B)

@[reducible] noncomputable def ec53842_1252_1_20677 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36) ec53842_1252_1_2203) :=
  fun (s : Nat) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 36) ec53842_1252_1_2203 (ec53842_1252_1_12272 s) (ec53842_1252_1_20661 s B)

@[reducible] noncomputable def ec53842_1252_1_20679 :
    Nat → Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1773580496000225252146077836982722630556514133200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_3194) :=
  fun (k s : Nat) (p : Nat.Primes) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_3194 (ec53842_1252_1_12320 s) (ec53842_1252_1_20660 k s p)

@[reducible] noncomputable def ec53842_1252_1_20680 :
    Nat → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 332124457259796103210141292332005772000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 332124457259796103210141292332005772000) ec53842_1252_1_3049) :=
  fun (k s : Nat) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 332124457259796103210141292332005772000) ec53842_1252_1_3049 (ec53842_1252_1_19956 s B) (ec53842_1252_1_20618 k s B)

@[reducible] noncomputable def ec53842_1252_1_20681 :
    Nat → Nat → Nat → Nat.Primes → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1951035452224365405039452209157621699911154500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1951035452224365405039452209157621699911154500) ec53842_1252_1_2897) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1951035452224365405039452209157621699911154500) ec53842_1252_1_2897 (ec53842_1252_1_19811 s B) (ec53842_1252_1_20643 c k s p B)

@[reducible] noncomputable def ec53842_1252_1_20682 :
    Nat → Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 13611192907819111256651340604668876161527200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13611192907819111256651340604668876161527200) ec53842_1252_1_2370) :=
  fun (k s : Nat) (p : Nat.Primes) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 13611192907819111256651340604668876161527200) ec53842_1252_1_2370 (ec53842_1252_1_20061 s p) (ec53842_1252_1_20612 k s p)

@[reducible] noncomputable def ec53842_1252_1_20683 :
    Nat → Nat → Nat → Nat.Primes → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6247538564456075083043115016763868285252403200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6247538564456075083043115016763868285252403200) ec53842_1252_1_3621) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6247538564456075083043115016763868285252403200) ec53842_1252_1_3621 (ec53842_1252_1_20493 c s p B) (ec53842_1252_1_20475 c k s B)

@[reducible] noncomputable def ec53842_1252_1_20685 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 87150978765690771357622953620276300) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 87150978765690771357622953620276300) ec53842_1252_1_2445) :=
  fun (s : Nat) (p : Nat.Primes) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 87150978765690771357622953620276300) ec53842_1252_1_2445 (ec53842_1252_1_19973 s p) (ec53842_1252_1_20627 s p)

@[reducible] noncomputable def ec53842_1252_1_20686 :
    Nat → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 332124457259796103210141292332006181200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 332124457259796103210141292332006181200) ec53842_1252_1_3529) :=
  fun (k s : Nat) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 332124457259796103210141292332006181200) ec53842_1252_1_3529 (ec53842_1252_1_19754 B) (ec53842_1252_1_20666 k s B)

@[reducible] noncomputable def ec53842_1252_1_20687 :
    Nat → Nat → Nat.Primes → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 70837317968069817968623628) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 70837317968069817968623628) ec53842_1252_1_703) :=
  fun (c s : Nat) (p : Nat.Primes) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 70837317968069817968623628) ec53842_1252_1_703 (ec53842_1252_1_20054 s B) (ec53842_1252_1_20617 c s p B)

@[reducible] noncomputable def ec53842_1252_1_20688 :
    Nat → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3600127704648171500445806374896543088) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3600127704648171500445806374896543088) ec53842_1252_1_3922) :=
  fun (k s : Nat) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3600127704648171500445806374896543088) ec53842_1252_1_3922 (ec53842_1252_1_19880 s B) (ec53842_1252_1_20647 k s B)

@[reducible] noncomputable def ec53842_1252_1_20689 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 136) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 136) ec53842_1252_1_2613) :=
  fun (s : Nat) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 136) ec53842_1252_1_2613 (ec53842_1252_1_12278 s) (ec53842_1252_1_20668 s B)

@[reducible] noncomputable def ec53842_1252_1_20690 :
    Nat → Nat → Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1267650598173055508220557280457523300) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1267650598173055508220557280457523300) ec53842_1252_1_1871) :=
  fun (c k s : Nat) (p : Nat.Primes) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1267650598173055508220557280457523300) ec53842_1252_1_1871 (ec53842_1252_1_11895 k) (ec53842_1252_1_20672 c s p)

@[reducible] noncomputable def ec53842_1252_1_20691 :
    Nat → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 311537811512089657728718793760513196052) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 311537811512089657728718793760513196052) ec53842_1252_1_3391) :=
  fun (k s : Nat) (B : Real) ↦ ec53842_1252_1_3747 (ec53842_1252_1_19811 s B) (ec53842_1252_1_20670 k s B)

@[reducible] noncomputable def ec53842_1252_1_20693 :
    Nat → Nat → Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 142750238123025875016552055780012) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 142750238123025875016552055780012) ec53842_1252_1_2664) :=
  fun (c k s : Nat) (p : Nat.Primes) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 142750238123025875016552055780012) ec53842_1252_1_2664 (ec53842_1252_1_11895 k) (ec53842_1252_1_20674 c s p)

@[reducible] noncomputable def ec53842_1252_1_20694 :
    Nat → Nat → Nat.Primes → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (c s : Nat) (p : Nat.Primes) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 70837317968069817968623628) ec53842_1252_1_1081 (ec53842_1252_1_20687 c s p B)

@[reducible] noncomputable def ec53842_1252_1_20700 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2176066475306332514589087402400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2176066475306332514589087402400) ec53842_1252_1_2547) :=
  fun (s : Nat) (p : Nat.Primes) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2176066475306332514589087402400) ec53842_1252_1_2547 (ec53842_1252_1_20065 s p) (ec53842_1252_1_20636 s p)

@[reducible] noncomputable def ec53842_1252_1_20702 :
    Nat → Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1773580496000225252146077836982722630556514133200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_3437) :=
  fun (k s : Nat) (p : Nat.Primes) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_3437 (ec53842_1252_1_12219 s) (ec53842_1252_1_20679 k s p)

@[reducible] noncomputable def ec53842_1252_1_20703 :
    Nat → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 311537811512089657728718793760513196052) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 311537811512089657728718793760513196052) ec53842_1252_1_3391) :=
  fun (k s : Nat) (B : Real) ↦ ec53842_1252_1_3747 (ec53842_1252_1_20078 s B) (ec53842_1252_1_20662 k s B)

@[reducible] noncomputable def ec53842_1252_1_20705 :
    Nat → Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 13611192907819111256651340604668876161527200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13611192907819111256651340604668876161527200) ec53842_1252_1_2716) :=
  fun (k s : Nat) (p : Nat.Primes) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 13611192907819111256651340604668876161527200) ec53842_1252_1_2716 (ec53842_1252_1_11895 k) (ec53842_1252_1_20682 k s p)

@[reducible] noncomputable def ec53842_1252_1_20706 :
    Nat → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 311537811512089657728718793760513196052) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 311537811512089657728718793760513196052) ec53842_1252_1_3731) :=
  fun (k s : Nat) (B : Real) ↦ ec53842_1252_1_3928 (ec53842_1252_1_12175 s) (ec53842_1252_1_20691 k s B)

@[reducible] noncomputable def ec53842_1252_1_20707 :
    Nat → Nat → Nat → Nat.Primes → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3310089766545638466850400064921246918579400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3310089766545638466850400064921246918579400) ec53842_1252_1_3620) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3310089766545638466850400064921246918579400) ec53842_1252_1_3620 (ec53842_1252_1_20259 c s p) (ec53842_1252_1_20609 c k s p B)

@[reducible] noncomputable def ec53842_1252_1_20709 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36) ec53842_1252_1_2463) :=
  fun (s : Nat) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 36) ec53842_1252_1_2463 (ec53842_1252_1_19754 B) (ec53842_1252_1_20677 s B)

@[reducible] noncomputable def ec53842_1252_1_20710 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32) ec53842_1252_1_2237) :=
  fun (s : Nat) (p : Nat.Primes) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 32) ec53842_1252_1_2237 (ec53842_1252_1_20061 s p) (ec53842_1252_1_20654 s p)

@[reducible] noncomputable def ec53842_1252_1_20711 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 87150978765690771357622953620276300) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 87150978765690771357622953620276300) ec53842_1252_1_2639) :=
  fun (s : Nat) (p : Nat.Primes) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 87150978765690771357622953620276300) ec53842_1252_1_2639 (ec53842_1252_1_12537 s) (ec53842_1252_1_20685 s p)

@[reducible] noncomputable def ec53842_1252_1_20712 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 136) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 136) ec53842_1252_1_2849) :=
  fun (s : Nat) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 136) ec53842_1252_1_2849 (ec53842_1252_1_12277 s) (ec53842_1252_1_20689 s B)

@[reducible] noncomputable def ec53842_1252_1_20713 :
    Nat → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3600127704648171500445806374896543088) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3600127704648171500445806374896543088) ec53842_1252_1_4094) :=
  fun (k s : Nat) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3600127704648171500445806374896543088) ec53842_1252_1_4094 (ec53842_1252_1_12257 s) (ec53842_1252_1_20688 k s B)

@[reducible] noncomputable def ec53842_1252_1_20714 :
    Nat → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 332124457259796103210141292332006181200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 332124457259796103210141292332006181200) ec53842_1252_1_3662) :=
  fun (k s : Nat) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 332124457259796103210141292332006181200) ec53842_1252_1_3662 (ec53842_1252_1_12278 s) (ec53842_1252_1_20686 k s B)

@[reducible] noncomputable def ec53842_1252_1_20716 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20763508359450288047528906652204634295600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20763508359450288047528906652204634295600) ec53842_1252_1_2160) :=
  fun (s : Nat) (p : Nat.Primes) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20763508359450288047528906652204634295600) ec53842_1252_1_2160 (ec53842_1252_1_20283 s p) (ec53842_1252_1_20608 s p)

@[reducible] noncomputable def ec53842_1252_1_20718 :
    Nat → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 332124457259796103210141292332005772000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 332124457259796103210141292332005772000) ec53842_1252_1_3356) :=
  fun (k s : Nat) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 332124457259796103210141292332005772000) ec53842_1252_1_3356 (ec53842_1252_1_19811 s B) (ec53842_1252_1_20680 k s B)

@[reducible] noncomputable def ec53842_1252_1_20719 :
    Nat → Nat → Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1267650598173055508220557280457523300) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1267650598173055508220557280457523300) ec53842_1252_1_2320) :=
  fun (c k s : Nat) (p : Nat.Primes) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1267650598173055508220557280457523300) ec53842_1252_1_2320 (ec53842_1252_1_12169 k) (ec53842_1252_1_20690 c k s p)

@[reducible] noncomputable def ec53842_1252_1_20720 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 176) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 176) ec53842_1252_1_1149) :=
  fun (s : Nat) (p : Nat.Primes) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 176) ec53842_1252_1_1149 (ec53842_1252_1_20185 s p) (ec53842_1252_1_20637 s p)

@[reducible] noncomputable def ec53842_1252_1_20723 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 36) ec53842_1252_1_2687 (ec53842_1252_1_20709 s B)

@[reducible] noncomputable def ec53842_1252_1_20727 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 32) ec53842_1252_1_2389 (ec53842_1252_1_20710 s p)

@[reducible] noncomputable def ec53842_1252_1_20728 :
    Nat → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 311537811512089657728718793760513196052) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 311537811512089657728718793760513196052) ec53842_1252_1_3835) :=
  fun (k s : Nat) (B : Real) ↦ ec53842_1252_1_4044 (ec53842_1252_1_11878 s) (ec53842_1252_1_20706 k s B)

@[reducible] noncomputable def ec53842_1252_1_20734 :
    Nat → Nat → Nat.Primes → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 104) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 104) ec53842_1252_1_2489) :=
  fun (c s : Nat) (p : Nat.Primes) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 104) ec53842_1252_1_2489 (ec53842_1252_1_19956 s B) (ec53842_1252_1_20675 c s p B)

@[reducible] noncomputable def ec53842_1252_1_20735 :
    Nat → Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4352132950612665029178174806400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4352132950612665029178174806400) ec53842_1252_1_3061) :=
  fun (k s : Nat) (p : Nat.Primes) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4352132950612665029178174806400) ec53842_1252_1_3061 (ec53842_1252_1_20019 s p) (ec53842_1252_1_20673 k s p)

@[reducible] noncomputable def ec53842_1252_1_20737 :
    Nat → Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2176066475306332514589087402400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2176066475306332514589087402400) ec53842_1252_1_2608) :=
  fun (k s : Nat) (p : Nat.Primes) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2176066475306332514589087402400) ec53842_1252_1_2608 (ec53842_1252_1_11895 k) (ec53842_1252_1_20700 s p)

@[reducible] noncomputable def ec53842_1252_1_20741 :
    Nat → Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1773580496000225252146077836982722630556514133200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_3748) :=
  fun (k s : Nat) (p : Nat.Primes) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_3748 (ec53842_1252_1_11886 s) (ec53842_1252_1_20702 k s p)

@[reducible] noncomputable def ec53842_1252_1_20745 :
    Nat → Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 13611192907819111256651340604668876161527200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13611192907819111256651340604668876161527200) ec53842_1252_1_2781) :=
  fun (k s : Nat) (p : Nat.Primes) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 13611192907819111256651340604668876161527200) ec53842_1252_1_2781 (ec53842_1252_1_12169 k) (ec53842_1252_1_20705 k s p)

@[reducible] noncomputable def ec53842_1252_1_20747 :
    Nat → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 332124457259796103210141292332006181200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 332124457259796103210141292332006181200) ec53842_1252_1_3943) :=
  fun (k s : Nat) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 332124457259796103210141292332006181200) ec53842_1252_1_3943 (ec53842_1252_1_12257 s) (ec53842_1252_1_20714 k s B)

@[reducible] noncomputable def ec53842_1252_1_20749 :
    Nat → Nat → Nat → Nat.Primes → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1951035452224365405039452209157621699911154500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1951035452224365405039452209157621699911154500) ec53842_1252_1_3052) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1951035452224365405039452209157621699911154500) ec53842_1252_1_3052 (ec53842_1252_1_19973 s p) (ec53842_1252_1_20681 c k s p B)

@[reducible] noncomputable def ec53842_1252_1_20751 :
    Nat → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 332124457259796103210141292332005772000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 332124457259796103210141292332005772000) ec53842_1252_1_3426) :=
  fun (k s : Nat) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 332124457259796103210141292332005772000) ec53842_1252_1_3426 (ec53842_1252_1_12342 s) (ec53842_1252_1_20718 k s B)

@[reducible] noncomputable def ec53842_1252_1_20752 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 176) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 176) ec53842_1252_1_1720) :=
  fun (s : Nat) (p : Nat.Primes) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 176) ec53842_1252_1_1720 (ec53842_1252_1_12324 s) (ec53842_1252_1_20720 s p)

@[reducible] noncomputable def ec53842_1252_1_20758 :
    Nat → Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (k s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4352132950612665029178174806400) ec53842_1252_1_3199 (ec53842_1252_1_20735 k s p)

@[reducible] noncomputable def ec53842_1252_1_20772 :
    Nat → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3600127704648171500445806374896543088) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3600127704648171500445806374896543088) ec53842_1252_1_4199) :=
  fun (k s : Nat) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3600127704648171500445806374896543088) ec53842_1252_1_4199 (ec53842_1252_1_19811 s B) (ec53842_1252_1_20713 k s B)

@[reducible] noncomputable def ec53842_1252_1_20774 :
    Nat → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 311537811512089657728718793760513196052) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 311537811512089657728718793760513196052) ec53842_1252_1_3731) :=
  fun (k s : Nat) (B : Real) ↦ ec53842_1252_1_3928 (ec53842_1252_1_19953 s B) (ec53842_1252_1_20703 k s B)

@[reducible] noncomputable def ec53842_1252_1_20775 :
    Nat → Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1773580496000225252146077836982722630556514133200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_3872) :=
  fun (k s : Nat) (p : Nat.Primes) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_3872 (ec53842_1252_1_11838 s) (ec53842_1252_1_20741 k s p)

@[reducible] noncomputable def ec53842_1252_1_20776 :
    Nat → Nat → Nat → Nat.Primes → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6247538564456075083043115016763868285252403200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6247538564456075083043115016763868285252403200) ec53842_1252_1_3909) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6247538564456075083043115016763868285252403200) ec53842_1252_1_3909 (ec53842_1252_1_20150 c s B) (ec53842_1252_1_20683 c k s p B)

@[reducible] noncomputable def ec53842_1252_1_20777 :
    Nat → Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 13611192907819111256651340604668876161527200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13611192907819111256651340604668876161527200) ec53842_1252_1_2961) :=
  fun (k s : Nat) (p : Nat.Primes) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 13611192907819111256651340604668876161527200) ec53842_1252_1_2961 (ec53842_1252_1_12281 s) (ec53842_1252_1_20745 k s p)

@[reducible] noncomputable def ec53842_1252_1_20782 :
    Nat → Nat → Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 142750238123025875016552055780012) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 142750238123025875016552055780012) ec53842_1252_1_2775) :=
  fun (c k s : Nat) (p : Nat.Primes) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 142750238123025875016552055780012) ec53842_1252_1_2775 (ec53842_1252_1_20065 s p) (ec53842_1252_1_20693 c k s p)

@[reducible] noncomputable def ec53842_1252_1_20783 :
    Nat → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 332124457259796103210141292332006181200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 332124457259796103210141292332006181200) ec53842_1252_1_4054) :=
  fun (k s : Nat) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 332124457259796103210141292332006181200) ec53842_1252_1_4054 (ec53842_1252_1_12320 s) (ec53842_1252_1_20747 k s B)

@[reducible] noncomputable def ec53842_1252_1_20785 :
    Nat → Nat → Nat → Nat.Primes → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1951035452224365405039452209157621699911154500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1951035452224365405039452209157621699911154500) ec53842_1252_1_3209) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1951035452224365405039452209157621699911154500) ec53842_1252_1_3209 (ec53842_1252_1_12419 s) (ec53842_1252_1_20749 c k s p B)

@[reducible] noncomputable def ec53842_1252_1_20786 :
    Nat → Nat → Nat.Primes → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 104) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 104) ec53842_1252_1_2661) :=
  fun (c s : Nat) (p : Nat.Primes) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 104) ec53842_1252_1_2661 (ec53842_1252_1_19811 s B) (ec53842_1252_1_20734 c s p B)

@[reducible] noncomputable def ec53842_1252_1_20787 :
    Nat → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 311537811512089657728718793760513196052) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 311537811512089657728718793760513196052) ec53842_1252_1_3835) :=
  fun (k s : Nat) (B : Real) ↦ ec53842_1252_1_4044 (ec53842_1252_1_11923 s) (ec53842_1252_1_20774 k s B)

@[reducible] noncomputable def ec53842_1252_1_20788 :
    Nat → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 311537811512089657728718793760513196052) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 311537811512089657728718793760513196052) ec53842_1252_1_4036) :=
  fun (k s : Nat) (B : Real) ↦ ec53842_1252_1_4267 (ec53842_1252_1_19956 s B) (ec53842_1252_1_20728 k s B)

@[reducible] noncomputable def ec53842_1252_1_20789 :
    Nat → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 332124457259796103210141292332005772000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 332124457259796103210141292332005772000) ec53842_1252_1_3689) :=
  fun (k s : Nat) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 332124457259796103210141292332005772000) ec53842_1252_1_3689 (ec53842_1252_1_12257 s) (ec53842_1252_1_20751 k s B)

@[reducible] noncomputable def ec53842_1252_1_20791 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 87150978765690771357622953620276300) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 87150978765690771357622953620276300) ec53842_1252_1_2763) :=
  fun (s : Nat) (p : Nat.Primes) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 87150978765690771357622953620276300) ec53842_1252_1_2763 (ec53842_1252_1_20061 s p) (ec53842_1252_1_20711 s p)

@[reducible] noncomputable def ec53842_1252_1_20792 :
    Nat → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3600127704648171500445806374896543088) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3600127704648171500445806374896543088) ec53842_1252_1_4400) :=
  fun (k s : Nat) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3600127704648171500445806374896543088) ec53842_1252_1_4400 ec53842_1252_1_327 (ec53842_1252_1_20772 k s B)

@[reducible] noncomputable def ec53842_1252_1_20793 :
    Nat → Nat → Nat → Nat.Primes → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3310089766545638466850400064921246918579400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3310089766545638466850400064921246918579400) ec53842_1252_1_3824) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3310089766545638466850400064921246918579400) ec53842_1252_1_3824 (ec53842_1252_1_20054 s B) (ec53842_1252_1_20707 c k s p B)

@[reducible] noncomputable def ec53842_1252_1_20797 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 136) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 136) ec53842_1252_1_2976) :=
  fun (s : Nat) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 136) ec53842_1252_1_2976 (ec53842_1252_1_20054 s B) (ec53842_1252_1_20712 s B)

@[reducible] noncomputable def ec53842_1252_1_20799 :
    Nat → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 311537811512089657728718793760513196052) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 311537811512089657728718793760513196052) ec53842_1252_1_4276) :=
  fun (k s : Nat) (B : Real) ↦ ec53842_1252_1_4409 (ec53842_1252_1_12342 s) (ec53842_1252_1_20788 k s B)

@[reducible] noncomputable def ec53842_1252_1_20800 :
    Nat → Nat → Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1267650598173055508220557280457523300) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1267650598173055508220557280457523300) ec53842_1252_1_2528) :=
  fun (c k s : Nat) (p : Nat.Primes) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1267650598173055508220557280457523300) ec53842_1252_1_2528 (ec53842_1252_1_20065 s p) (ec53842_1252_1_20719 c k s p)

@[reducible] noncomputable def ec53842_1252_1_20801 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20763508359450288047528906652204634295600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20763508359450288047528906652204634295600) ec53842_1252_1_2538) :=
  fun (s : Nat) (p : Nat.Primes) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20763508359450288047528906652204634295600) ec53842_1252_1_2538 (ec53842_1252_1_20096 s p) (ec53842_1252_1_20716 s p)

@[reducible] noncomputable def ec53842_1252_1_20802 :
    Nat → Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 13611192907819111256651340604668876161527200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13611192907819111256651340604668876161527200) ec53842_1252_1_3342) :=
  fun (k s : Nat) (p : Nat.Primes) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 13611192907819111256651340604668876161527200) ec53842_1252_1_3342 (ec53842_1252_1_12080 s) (ec53842_1252_1_20777 k s p)

@[reducible] noncomputable def ec53842_1252_1_20804 :
    Nat → Nat → Nat → Nat.Primes → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 190658605344196358897279427811492541235300) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 190658605344196358897279427811492541235300) ec53842_1252_1_3317) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 190658605344196358897279427811492541235300) ec53842_1252_1_3317 (ec53842_1252_1_20493 c s p B) (ec53842_1252_1_20619 c k s p B)

@[reducible] noncomputable def ec53842_1252_1_20805 :
    Nat → Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2176066475306332514589087402400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2176066475306332514589087402400) ec53842_1252_1_2875) :=
  fun (k s : Nat) (p : Nat.Primes) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2176066475306332514589087402400) ec53842_1252_1_2875 (ec53842_1252_1_20019 s p) (ec53842_1252_1_20737 k s p)

@[reducible] noncomputable def ec53842_1252_1_20806 :
    Nat → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 311537811512089657728718793760513196052) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 311537811512089657728718793760513196052) ec53842_1252_1_4036) :=
  fun (k s : Nat) (B : Real) ↦ ec53842_1252_1_4267 (ec53842_1252_1_19754 B) (ec53842_1252_1_20787 k s B)

@[reducible] noncomputable def ec53842_1252_1_20807 :
    Nat → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 332124457259796103210141292332006181200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 332124457259796103210141292332006181200) ec53842_1252_1_4266) :=
  fun (k s : Nat) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 332124457259796103210141292332006181200) ec53842_1252_1_4266 (ec53842_1252_1_11923 s) (ec53842_1252_1_20783 k s B)

@[reducible] noncomputable def ec53842_1252_1_20809 :
    Nat → Nat → Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 142750238123025875016552055780012) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 142750238123025875016552055780012) ec53842_1252_1_3006) :=
  fun (c k s : Nat) (p : Nat.Primes) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 142750238123025875016552055780012) ec53842_1252_1_3006 (ec53842_1252_1_12169 k) (ec53842_1252_1_20782 c k s p)

@[reducible] noncomputable def ec53842_1252_1_20812 :
    Nat → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (k s : Nat) (B : Real) ↦ ec53842_1252_1_4529 (ec53842_1252_1_20799 k s B)

@[reducible] noncomputable def ec53842_1252_1_20820 :
    Nat → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 332124457259796103210141292332005772000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 332124457259796103210141292332005772000) ec53842_1252_1_3822) :=
  fun (k s : Nat) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 332124457259796103210141292332005772000) ec53842_1252_1_3822 (ec53842_1252_1_12320 s) (ec53842_1252_1_20789 k s B)

@[reducible] noncomputable def ec53842_1252_1_20824 :
    Nat → Nat → Nat.Primes → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 104) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 104) ec53842_1252_1_2871) :=
  fun (c s : Nat) (p : Nat.Primes) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 104) ec53842_1252_1_2871 (ec53842_1252_1_12342 s) (ec53842_1252_1_20786 c s p B)

@[reducible] noncomputable def ec53842_1252_1_20828 :
    Nat → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3600127704648171500445806374896543088) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3600127704648171500445806374896543088) ec53842_1252_1_4669) :=
  fun (k s : Nat) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3600127704648171500445806374896543088) ec53842_1252_1_4669 (ec53842_1252_1_12166 s) (ec53842_1252_1_20792 k s B)

@[reducible] noncomputable def ec53842_1252_1_20829 :
    Nat → Nat → Nat → Nat.Primes → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3310089766545638466850400064921246918579400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3310089766545638466850400064921246918579400) ec53842_1252_1_4083) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3310089766545638466850400064921246918579400) ec53842_1252_1_4083 (ec53842_1252_1_12215 s) (ec53842_1252_1_20793 c k s p B)

@[reducible] noncomputable def ec53842_1252_1_20830 :
    Nat → Nat → Nat.Primes → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1773580496000225252146077836982722630556514133200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_4091) :=
  fun (k s : Nat) (p : Nat.Primes) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_4091 (ec53842_1252_1_19900 s B) (ec53842_1252_1_20775 k s p)

@[reducible] noncomputable def ec53842_1252_1_20831 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 87150978765690771357622953620276300) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 87150978765690771357622953620276300) ec53842_1252_1_3074) :=
  fun (s : Nat) (p : Nat.Primes) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 87150978765690771357622953620276300) ec53842_1252_1_3074 (ec53842_1252_1_12299 s) (ec53842_1252_1_20791 s p)

@[reducible] noncomputable def ec53842_1252_1_20832 :
    Nat → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 311537811512089657728718793760513196052) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 311537811512089657728718793760513196052) ec53842_1252_1_4276) :=
  fun (k s : Nat) (B : Real) ↦ ec53842_1252_1_4409 (ec53842_1252_1_11868 s) (ec53842_1252_1_20806 k s B)

@[reducible] noncomputable def ec53842_1252_1_20836 :
    Nat → Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 13611192907819111256651340604668876161527200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13611192907819111256651340604668876161527200) ec53842_1252_1_3508) :=
  fun (k s : Nat) (p : Nat.Primes) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 13611192907819111256651340604668876161527200) ec53842_1252_1_3508 (ec53842_1252_1_12219 s) (ec53842_1252_1_20802 k s p)

@[reducible] noncomputable def ec53842_1252_1_20837 :
    Nat → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (k s : Nat) (B : Real) ↦ ec53842_1252_1_4529 (ec53842_1252_1_20832 k s B)

@[reducible] noncomputable def ec53842_1252_1_20839 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20763508359450288047528906652204634295600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20763508359450288047528906652204634295600) ec53842_1252_1_2629) :=
  fun (s : Nat) (p : Nat.Primes) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20763508359450288047528906652204634295600) ec53842_1252_1_2629 (ec53842_1252_1_12512 s) (ec53842_1252_1_20801 s p)

@[reducible] noncomputable def ec53842_1252_1_20843 :
    Nat → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 332124457259796103210141292332006181200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 332124457259796103210141292332006181200) ec53842_1252_1_4386) :=
  fun (k s : Nat) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 332124457259796103210141292332006181200) ec53842_1252_1_4386 (ec53842_1252_1_11881 s) (ec53842_1252_1_20807 k s B)

@[reducible] noncomputable def ec53842_1252_1_20846 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 176) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 176) ec53842_1252_1_1950) :=
  fun (s : Nat) (p : Nat.Primes) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 176) ec53842_1252_1_1950 (ec53842_1252_1_20096 s p) (ec53842_1252_1_20752 s p)

@[reducible] noncomputable def ec53842_1252_1_20848 :
    Nat → Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2176066475306332514589087402400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2176066475306332514589087402400) ec53842_1252_1_2942) :=
  fun (k s : Nat) (p : Nat.Primes) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2176066475306332514589087402400) ec53842_1252_1_2942 (ec53842_1252_1_12169 k) (ec53842_1252_1_20805 k s p)

@[reducible] noncomputable def ec53842_1252_1_20851 :
    Nat → Nat → Nat → Nat.Primes → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1951035452224365405039452209157621699911154500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1951035452224365405039452209157621699911154500) ec53842_1252_1_3441) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1951035452224365405039452209157621699911154500) ec53842_1252_1_3441 (ec53842_1252_1_19923 s p) (ec53842_1252_1_20785 c k s p B)

@[reducible] noncomputable def ec53842_1252_1_20860 :
    Nat → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 332124457259796103210141292332005772000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 332124457259796103210141292332005772000) ec53842_1252_1_4090) :=
  fun (k s : Nat) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 332124457259796103210141292332005772000) ec53842_1252_1_4090 (ec53842_1252_1_19754 B) (ec53842_1252_1_20820 k s B)

@[reducible] noncomputable def ec53842_1252_1_20861 :
    Nat → Nat → Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1267650598173055508220557280457523300) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1267650598173055508220557280457523300) ec53842_1252_1_2663) :=
  fun (c k s : Nat) (p : Nat.Primes) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1267650598173055508220557280457523300) ec53842_1252_1_2663 (ec53842_1252_1_19857 p) (ec53842_1252_1_20800 c k s p)

@[reducible] noncomputable def ec53842_1252_1_20862 :
    Nat → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3600127704648171500445806374896543088) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3600127704648171500445806374896543088) ec53842_1252_1_4735) :=
  fun (k s : Nat) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3600127704648171500445806374896543088) ec53842_1252_1_4735 (ec53842_1252_1_12135 s) (ec53842_1252_1_20828 k s B)

@[reducible] noncomputable def ec53842_1252_1_20863 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 87150978765690771357622953620276300) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 87150978765690771357622953620276300) ec53842_1252_1_3296) :=
  fun (s : Nat) (p : Nat.Primes) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 87150978765690771357622953620276300) ec53842_1252_1_3296 (ec53842_1252_1_12082 s) (ec53842_1252_1_20831 s p)

@[reducible] noncomputable def ec53842_1252_1_20867 :
    Nat → Nat → Nat.Primes → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1773580496000225252146077836982722630556514133200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_4233) :=
  fun (k s : Nat) (p : Nat.Primes) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_4233 (ec53842_1252_1_19734 s B) (ec53842_1252_1_20830 k s p B)

@[reducible] noncomputable def ec53842_1252_1_20870 :
    Nat → Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20763508359450288047528906652204634295600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20763508359450288047528906652204634295600) ec53842_1252_1_2855) :=
  fun (k s : Nat) (p : Nat.Primes) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20763508359450288047528906652204634295600) ec53842_1252_1_2855 (ec53842_1252_1_11895 k) (ec53842_1252_1_20839 s p)

@[reducible] noncomputable def ec53842_1252_1_20871 :
    Nat → Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 13611192907819111256651340604668876161527200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13611192907819111256651340604668876161527200) ec53842_1252_1_3683) :=
  fun (k s : Nat) (p : Nat.Primes) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 13611192907819111256651340604668876161527200) ec53842_1252_1_3683 (ec53842_1252_1_11838 s) (ec53842_1252_1_20836 k s p)

@[reducible] noncomputable def ec53842_1252_1_20873 :
    Nat → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 332124457259796103210141292332006181200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 332124457259796103210141292332006181200) ec53842_1252_1_4568) :=
  fun (k s : Nat) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 332124457259796103210141292332006181200) ec53842_1252_1_4568 (ec53842_1252_1_11886 s) (ec53842_1252_1_20843 k s B)

@[reducible] noncomputable def ec53842_1252_1_20874 :
    Nat → Nat → Nat → Nat.Primes → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3310089766545638466850400064921246918579400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3310089766545638466850400064921246918579400) ec53842_1252_1_4306) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3310089766545638466850400064921246918579400) ec53842_1252_1_4306 (ec53842_1252_1_19837 s B) (ec53842_1252_1_20829 c k s p B)

@[reducible] noncomputable def ec53842_1252_1_20876 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 136) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 136) ec53842_1252_1_3270) :=
  fun (s : Nat) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 136) ec53842_1252_1_3270 (ec53842_1252_1_20060 s B) (ec53842_1252_1_20797 s B)

@[reducible] noncomputable def ec53842_1252_1_20878 :
    Nat → Nat → Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1267650598173055508220557280457523300) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1267650598173055508220557280457523300) ec53842_1252_1_2862) :=
  fun (c k s : Nat) (p : Nat.Primes) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1267650598173055508220557280457523300) ec53842_1252_1_2862 (ec53842_1252_1_12175 s) (ec53842_1252_1_20861 c k s p)

@[reducible] noncomputable def ec53842_1252_1_20879 :
    Nat → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 332124457259796103210141292332005772000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 332124457259796103210141292332005772000) ec53842_1252_1_4305) :=
  fun (k s : Nat) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 332124457259796103210141292332005772000) ec53842_1252_1_4305 (ec53842_1252_1_12272 s) (ec53842_1252_1_20860 k s B)

@[reducible] noncomputable def ec53842_1252_1_20880 :
    Nat → Nat → Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 142750238123025875016552055780012) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 142750238123025875016552055780012) ec53842_1252_1_3295) :=
  fun (c k s : Nat) (p : Nat.Primes) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 142750238123025875016552055780012) ec53842_1252_1_3295 (ec53842_1252_1_20019 s p) (ec53842_1252_1_20809 c k s p)

@[reducible] noncomputable def ec53842_1252_1_20881 :
    Nat → Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 87150978765690771357622953620276300) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 87150978765690771357622953620276300) ec53842_1252_1_3533) :=
  fun (k s : Nat) (p : Nat.Primes) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 87150978765690771357622953620276300) ec53842_1252_1_3533 (ec53842_1252_1_11895 k) (ec53842_1252_1_20863 s p)

@[reducible] noncomputable def ec53842_1252_1_20885 :
    Nat → Nat → Nat → Nat.Primes → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 190658605344196358897279427811492541235300) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 190658605344196358897279427811492541235300) ec53842_1252_1_3479) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 190658605344196358897279427811492541235300) ec53842_1252_1_3479 (ec53842_1252_1_20150 c s B) (ec53842_1252_1_20804 c k s p B)

@[reducible] noncomputable def ec53842_1252_1_20886 :
    Nat → Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20763508359450288047528906652204634295600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20763508359450288047528906652204634295600) ec53842_1252_1_2950) :=
  fun (k s : Nat) (p : Nat.Primes) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20763508359450288047528906652204634295600) ec53842_1252_1_2950 (ec53842_1252_1_12169 k) (ec53842_1252_1_20870 k s p)

@[reducible] noncomputable def ec53842_1252_1_20887 :
    Nat → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 332124457259796103210141292332006181200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 332124457259796103210141292332006181200) ec53842_1252_1_4855) :=
  fun (k s : Nat) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 332124457259796103210141292332006181200) ec53842_1252_1_4855 (ec53842_1252_1_11878 s) (ec53842_1252_1_20873 k s B)

@[reducible] noncomputable def ec53842_1252_1_20889 :
    Nat → Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2176066475306332514589087402400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2176066475306332514589087402400) ec53842_1252_1_3303) :=
  fun (k s : Nat) (p : Nat.Primes) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2176066475306332514589087402400) ec53842_1252_1_3303 (ec53842_1252_1_19943 p) (ec53842_1252_1_20848 k s p)

@[reducible] noncomputable def ec53842_1252_1_20890 :
    Nat → Nat → Nat → Nat.Primes → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6247538564456075083043115016763868285252403200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6247538564456075083043115016763868285252403200) ec53842_1252_1_4019) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6247538564456075083043115016763868285252403200) ec53842_1252_1_4019 (ec53842_1252_1_20332 s p) (ec53842_1252_1_20776 c k s p B)

@[reducible] noncomputable def ec53842_1252_1_20891 :
    Nat → Nat → Nat → Nat.Primes → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3310089766545638466850400064921246918579400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3310089766545638466850400064921246918579400) ec53842_1252_1_4365) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3310089766545638466850400064921246918579400) ec53842_1252_1_4365 (ec53842_1252_1_19754 B) (ec53842_1252_1_20874 c k s p B)

@[reducible] noncomputable def ec53842_1252_1_20893 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 136) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 136) ec53842_1252_1_3428) :=
  fun (s : Nat) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 136) ec53842_1252_1_3428 (ec53842_1252_1_12292 s) (ec53842_1252_1_20876 s B)

@[reducible] noncomputable def ec53842_1252_1_20894 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 176) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 176) ec53842_1252_1_2218) :=
  fun (s : Nat) (p : Nat.Primes) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 176) ec53842_1252_1_2218 (ec53842_1252_1_19973 s p) (ec53842_1252_1_20846 s p)

@[reducible] noncomputable def ec53842_1252_1_20896 :
    Nat → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 332124457259796103210141292332005772000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 332124457259796103210141292332005772000) ec53842_1252_1_4427) :=
  fun (k s : Nat) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 332124457259796103210141292332005772000) ec53842_1252_1_4427 (ec53842_1252_1_12288 s) (ec53842_1252_1_20879 k s B)

@[reducible] noncomputable def ec53842_1252_1_20897 :
    Nat → Nat → Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 142750238123025875016552055780012) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 142750238123025875016552055780012) ec53842_1252_1_3408) :=
  fun (c k s : Nat) (p : Nat.Primes) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 142750238123025875016552055780012) ec53842_1252_1_3408 (ec53842_1252_1_12414 k) (ec53842_1252_1_20880 c k s p)

@[reducible] noncomputable def ec53842_1252_1_20898 :
    Nat → Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 87150978765690771357622953620276300) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 87150978765690771357622953620276300) ec53842_1252_1_3729) :=
  fun (k s : Nat) (p : Nat.Primes) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 87150978765690771357622953620276300) ec53842_1252_1_3729 (ec53842_1252_1_12169 k) (ec53842_1252_1_20881 k s p)

@[reducible] noncomputable def ec53842_1252_1_20899 :
    Nat → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3600127704648171500445806374896543088) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3600127704648171500445806374896543088) ec53842_1252_1_4946) :=
  fun (k s : Nat) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3600127704648171500445806374896543088) ec53842_1252_1_4946 (ec53842_1252_1_19956 s B) (ec53842_1252_1_20862 k s B)

@[reducible] noncomputable def ec53842_1252_1_20902 :
    Nat → Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20763508359450288047528906652204634295600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20763508359450288047528906652204634295600) ec53842_1252_1_3311) :=
  fun (k s : Nat) (p : Nat.Primes) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20763508359450288047528906652204634295600) ec53842_1252_1_3311 (ec53842_1252_1_11868 s) (ec53842_1252_1_20886 k s p)

@[reducible] noncomputable def ec53842_1252_1_20903 :
    Nat → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 332124457259796103210141292332006181200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 332124457259796103210141292332006181200) ec53842_1252_1_4998) :=
  fun (k s : Nat) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 332124457259796103210141292332006181200) ec53842_1252_1_4998 (ec53842_1252_1_12121 s) (ec53842_1252_1_20887 k s B)

@[reducible] noncomputable def ec53842_1252_1_20905 :
    Nat → Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2176066475306332514589087402400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2176066475306332514589087402400) ec53842_1252_1_3404) :=
  fun (k s : Nat) (p : Nat.Primes) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2176066475306332514589087402400) ec53842_1252_1_3404 (ec53842_1252_1_11878 s) (ec53842_1252_1_20889 k s p)

@[reducible] noncomputable def ec53842_1252_1_20907 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 176) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 176) ec53842_1252_1_2442) :=
  fun (s : Nat) (p : Nat.Primes) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 176) ec53842_1252_1_2442 (ec53842_1252_1_12512 s) (ec53842_1252_1_20894 s p)

@[reducible] noncomputable def ec53842_1252_1_20908 :
    Nat → Nat → Nat → Nat.Primes → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6247538564456075083043115016763868285252403200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6247538564456075083043115016763868285252403200) ec53842_1252_1_4243) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6247538564456075083043115016763868285252403200) ec53842_1252_1_4243 (ec53842_1252_1_12278 s) (ec53842_1252_1_20890 c k s p B)

@[reducible] noncomputable def ec53842_1252_1_20909 :
    Nat → Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 87150978765690771357622953620276300) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 87150978765690771357622953620276300) ec53842_1252_1_3803) :=
  fun (k s : Nat) (p : Nat.Primes) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 87150978765690771357622953620276300) ec53842_1252_1_3803 (ec53842_1252_1_11878 s) (ec53842_1252_1_20898 k s p)

@[reducible] noncomputable def ec53842_1252_1_20910 :
    Nat → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 332124457259796103210141292332005772000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 332124457259796103210141292332005772000) ec53842_1252_1_4597) :=
  fun (k s : Nat) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 332124457259796103210141292332005772000) ec53842_1252_1_4597 (ec53842_1252_1_11886 s) (ec53842_1252_1_20896 k s B)

@[reducible] noncomputable def ec53842_1252_1_20914 :
    Nat → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3600127704648171500445806374896543088) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3600127704648171500445806374896543088) ec53842_1252_1_5130) :=
  fun (k s : Nat) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3600127704648171500445806374896543088) ec53842_1252_1_5130 (ec53842_1252_1_12342 s) (ec53842_1252_1_20899 k s B)

@[reducible] noncomputable def ec53842_1252_1_20916 :
    Nat → Nat → Nat.Primes → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 104) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 104) ec53842_1252_1_3086) :=
  fun (c s : Nat) (p : Nat.Primes) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 104) ec53842_1252_1_3086 (ec53842_1252_1_20324 c s p) (ec53842_1252_1_20824 c s p B)

@[reducible] noncomputable def ec53842_1252_1_20918 :
    Nat → Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 13611192907819111256651340604668876161527200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13611192907819111256651340604668876161527200) ec53842_1252_1_3901) :=
  fun (k s : Nat) (p : Nat.Primes) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 13611192907819111256651340604668876161527200) ec53842_1252_1_3901 (ec53842_1252_1_20096 s p) (ec53842_1252_1_20871 k s p)

@[reducible] noncomputable def ec53842_1252_1_20926 :
    Nat → Nat → Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1267650598173055508220557280457523300) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1267650598173055508220557280457523300) ec53842_1252_1_3070) :=
  fun (c k s : Nat) (p : Nat.Primes) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1267650598173055508220557280457523300) ec53842_1252_1_3070 (ec53842_1252_1_20019 s p) (ec53842_1252_1_20878 c k s p)

@[reducible] noncomputable def ec53842_1252_1_20927 :
    Nat → Nat → Nat → Nat.Primes → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 190658605344196358897279427811492541235300) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 190658605344196358897279427811492541235300) ec53842_1252_1_3653) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 190658605344196358897279427811492541235300) ec53842_1252_1_3653 (ec53842_1252_1_19943 p) (ec53842_1252_1_20885 c k s p B)

@[reducible] noncomputable def ec53842_1252_1_20934 :
    Nat → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 332124457259796103210141292332006181200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 332124457259796103210141292332006181200) ec53842_1252_1_5111) :=
  fun (k s : Nat) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 332124457259796103210141292332006181200) ec53842_1252_1_5111 (ec53842_1252_1_12128 s) (ec53842_1252_1_20903 k s B)

@[reducible] noncomputable def ec53842_1252_1_20935 :
    Nat → Nat → Nat → Nat.Primes → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1951035452224365405039452209157621699911154500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1951035452224365405039452209157621699911154500) ec53842_1252_1_3758) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1951035452224365405039452209157621699911154500) ec53842_1252_1_3758 (ec53842_1252_1_20288 s p) (ec53842_1252_1_20851 c k s p B)

@[reducible] noncomputable def ec53842_1252_1_20936 :
    Nat → Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2176066475306332514589087402400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2176066475306332514589087402400) ec53842_1252_1_3670) :=
  fun (k s : Nat) (p : Nat.Primes) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2176066475306332514589087402400) ec53842_1252_1_3670 (ec53842_1252_1_12098 s) (ec53842_1252_1_20905 k s p)

@[reducible] noncomputable def ec53842_1252_1_20939 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 176) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 176) ec53842_1252_1_2597) :=
  fun (s : Nat) (p : Nat.Primes) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 176) ec53842_1252_1_2597 (ec53842_1252_1_12166 s) (ec53842_1252_1_20907 s p)

@[reducible] noncomputable def ec53842_1252_1_20940 :
    Nat → Nat → Nat → Nat.Primes → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6247538564456075083043115016763868285252403200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6247538564456075083043115016763868285252403200) ec53842_1252_1_4347) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6247538564456075083043115016763868285252403200) ec53842_1252_1_4347 (ec53842_1252_1_614 c) (ec53842_1252_1_20908 c k s p B)

@[reducible] noncomputable def ec53842_1252_1_20942 :
    Nat → Nat → Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 142750238123025875016552055780012) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 142750238123025875016552055780012) ec53842_1252_1_3735) :=
  fun (c k s : Nat) (p : Nat.Primes) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 142750238123025875016552055780012) ec53842_1252_1_3735 (ec53842_1252_1_19943 p) (ec53842_1252_1_20897 c k s p)

@[reducible] noncomputable def ec53842_1252_1_20943 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 136) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 136) ec53842_1252_1_3650) :=
  fun (s : Nat) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 136) ec53842_1252_1_3650 (ec53842_1252_1_19984 s B) (ec53842_1252_1_20893 s B)

@[reducible] noncomputable def ec53842_1252_1_20944 :
    Nat → Nat → Nat → Nat.Primes → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3310089766545638466850400064921246918579400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3310089766545638466850400064921246918579400) ec53842_1252_1_4590) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3310089766545638466850400064921246918579400) ec53842_1252_1_4590 (ec53842_1252_1_19956 s B) (ec53842_1252_1_20891 c k s p B)

@[reducible] noncomputable def ec53842_1252_1_20945 :
    Nat → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3600127704648171500445806374896543088) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3600127704648171500445806374896543088) ec53842_1252_1_5200) :=
  fun (k s : Nat) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3600127704648171500445806374896543088) ec53842_1252_1_5200 ec53842_1252_1_3009 (ec53842_1252_1_20914 k s B)

@[reducible] noncomputable def ec53842_1252_1_20946 :
    Nat → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 332124457259796103210141292332005772000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 332124457259796103210141292332005772000) ec53842_1252_1_4824) :=
  fun (k s : Nat) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 332124457259796103210141292332005772000) ec53842_1252_1_4824 (ec53842_1252_1_11923 s) (ec53842_1252_1_20910 k s B)

@[reducible] noncomputable def ec53842_1252_1_20947 :
    Nat → Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (k s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2176066475306332514589087402400) ec53842_1252_1_3938 (ec53842_1252_1_20936 k s p)

@[reducible] noncomputable def ec53842_1252_1_20950 :
    Nat → Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 13611192907819111256651340604668876161527200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13611192907819111256651340604668876161527200) ec53842_1252_1_4111) :=
  fun (k s : Nat) (p : Nat.Primes) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 13611192907819111256651340604668876161527200) ec53842_1252_1_4111 (ec53842_1252_1_11914 s) (ec53842_1252_1_20918 k s p)

@[reducible] noncomputable def ec53842_1252_1_20956 :
    Nat → Nat → Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1267650598173055508220557280457523300) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1267650598173055508220557280457523300) ec53842_1252_1_3243) :=
  fun (c k s : Nat) (p : Nat.Primes) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1267650598173055508220557280457523300) ec53842_1252_1_3243 (ec53842_1252_1_11878 s) (ec53842_1252_1_20926 c k s p)

@[reducible] noncomputable def ec53842_1252_1_20964 :
    Nat → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 332124457259796103210141292332006181200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 332124457259796103210141292332006181200) ec53842_1252_1_5239) :=
  fun (k s : Nat) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 332124457259796103210141292332006181200) ec53842_1252_1_5239 (ec53842_1252_1_12466 s) (ec53842_1252_1_20934 k s B)

@[reducible] noncomputable def ec53842_1252_1_20967 :
    Nat → Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20763508359450288047528906652204634295600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20763508359450288047528906652204634295600) ec53842_1252_1_3435) :=
  fun (k s : Nat) (p : Nat.Primes) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20763508359450288047528906652204634295600) ec53842_1252_1_3435 (ec53842_1252_1_19973 s p) (ec53842_1252_1_20902 k s p)

@[reducible] noncomputable def ec53842_1252_1_20970 :
    Nat → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3600127704648171500445806374896543088) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3600127704648171500445806374896543088) ec53842_1252_1_5336) :=
  fun (k s : Nat) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3600127704648171500445806374896543088) ec53842_1252_1_5336 (ec53842_1252_1_12288 s) (ec53842_1252_1_20945 k s B)

@[reducible] noncomputable def ec53842_1252_1_20971 :
    Nat → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 332124457259796103210141292332005772000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 332124457259796103210141292332005772000) ec53842_1252_1_4971) :=
  fun (k s : Nat) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 332124457259796103210141292332005772000) ec53842_1252_1_4971 (ec53842_1252_1_11868 s) (ec53842_1252_1_20946 k s B)

@[reducible] noncomputable def ec53842_1252_1_20973 :
    Nat → Nat → Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 142750238123025875016552055780012) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 142750238123025875016552055780012) ec53842_1252_1_3807) :=
  fun (c k s : Nat) (p : Nat.Primes) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 142750238123025875016552055780012) ec53842_1252_1_3807 (ec53842_1252_1_11878 s) (ec53842_1252_1_20942 c k s p)

@[reducible] noncomputable def ec53842_1252_1_20974 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 136) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 136) ec53842_1252_1_3823) :=
  fun (s : Nat) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 136) ec53842_1252_1_3823 (ec53842_1252_1_12288 s) (ec53842_1252_1_20943 s B)

@[reducible] noncomputable def ec53842_1252_1_20975 :
    Nat → Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 13611192907819111256651340604668876161527200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13611192907819111256651340604668876161527200) ec53842_1252_1_4231) :=
  fun (k s : Nat) (p : Nat.Primes) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 13611192907819111256651340604668876161527200) ec53842_1252_1_4231 (ec53842_1252_1_12512 s) (ec53842_1252_1_20950 k s p)

@[reducible] noncomputable def ec53842_1252_1_20976 :
    Nat → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 332124457259796103210141292332006181200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 332124457259796103210141292332006181200) ec53842_1252_1_5374) :=
  fun (k s : Nat) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 332124457259796103210141292332006181200) ec53842_1252_1_5374 ec53842_1252_1_3009 (ec53842_1252_1_20964 k s B)

@[reducible] noncomputable def ec53842_1252_1_20977 :
    Nat → Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 87150978765690771357622953620276300) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 87150978765690771357622953620276300) ec53842_1252_1_4009) :=
  fun (k s : Nat) (p : Nat.Primes) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 87150978765690771357622953620276300) ec53842_1252_1_4009 (ec53842_1252_1_20052 s p) (ec53842_1252_1_20909 k s p)

@[reducible] noncomputable def ec53842_1252_1_20978 :
    Nat → Nat → Nat → Nat.Primes → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3310089766545638466850400064921246918579400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3310089766545638466850400064921246918579400) ec53842_1252_1_4760) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3310089766545638466850400064921246918579400) ec53842_1252_1_4760 (ec53842_1252_1_19811 s B) (ec53842_1252_1_20944 c k s p B)

@[reducible] noncomputable def ec53842_1252_1_20980 :
    Nat → Nat → Nat → Nat.Primes → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1773580496000225252146077836982722630556514133200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_4482) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_4482 (ec53842_1252_1_20409 c s p B) (ec53842_1252_1_20867 k s p B)

@[reducible] noncomputable def ec53842_1252_1_20981 :
    Nat → Nat → Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 142750238123025875016552055780012) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 142750238123025875016552055780012) ec53842_1252_1_4012) :=
  fun (c k s : Nat) (p : Nat.Primes) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 142750238123025875016552055780012) ec53842_1252_1_4012 (ec53842_1252_1_12320 s) (ec53842_1252_1_20973 c k s p)

@[reducible] noncomputable def ec53842_1252_1_20982 :
    Nat → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 332124457259796103210141292332005772000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 332124457259796103210141292332005772000) ec53842_1252_1_5088) :=
  fun (k s : Nat) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 332124457259796103210141292332005772000) ec53842_1252_1_5088 (ec53842_1252_1_12121 s) (ec53842_1252_1_20971 k s B)

@[reducible] noncomputable def ec53842_1252_1_20983 :
    Nat → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3600127704648171500445806374896543088) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3600127704648171500445806374896543088) ec53842_1252_1_5477) :=
  fun (k s : Nat) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3600127704648171500445806374896543088) ec53842_1252_1_5477 (ec53842_1252_1_12121 s) (ec53842_1252_1_20970 k s B)

@[reducible] noncomputable def ec53842_1252_1_20984 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 136) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 136) ec53842_1252_1_4081) :=
  fun (s : Nat) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 136) ec53842_1252_1_4081 (ec53842_1252_1_11881 s) (ec53842_1252_1_20974 s B)

@[reducible] noncomputable def ec53842_1252_1_20986 :
    Nat → Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 13611192907819111256651340604668876161527200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13611192907819111256651340604668876161527200) ec53842_1252_1_4426) :=
  fun (k s : Nat) (p : Nat.Primes) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 13611192907819111256651340604668876161527200) ec53842_1252_1_4426 (ec53842_1252_1_12166 s) (ec53842_1252_1_20975 k s p)

@[reducible] noncomputable def ec53842_1252_1_20989 :
    Nat → Nat → Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1267650598173055508220557280457523300) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1267650598173055508220557280457523300) ec53842_1252_1_3534) :=
  fun (c k s : Nat) (p : Nat.Primes) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1267650598173055508220557280457523300) ec53842_1252_1_3534 (ec53842_1252_1_19943 p) (ec53842_1252_1_20956 c k s p)

@[reducible] noncomputable def ec53842_1252_1_20990 :
    Nat → Nat → Nat → Nat.Primes → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6247538564456075083043115016763868285252403200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6247538564456075083043115016763868285252403200) ec53842_1252_1_4671) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6247538564456075083043115016763868285252403200) ec53842_1252_1_4671 (ec53842_1252_1_20054 s B) (ec53842_1252_1_20940 c k s p B)

@[reducible] noncomputable def ec53842_1252_1_20991 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 176) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 176) ec53842_1252_1_2823) :=
  fun (s : Nat) (p : Nat.Primes) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 176) ec53842_1252_1_2823 (ec53842_1252_1_20061 s p) (ec53842_1252_1_20939 s p)

@[reducible] noncomputable def ec53842_1252_1_20992 :
    Nat → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 332124457259796103210141292332006181200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 332124457259796103210141292332006181200) ec53842_1252_1_5491) :=
  fun (k s : Nat) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 332124457259796103210141292332006181200) ec53842_1252_1_5491 (ec53842_1252_1_12207 s) (ec53842_1252_1_20976 k s B)

@[reducible] noncomputable def ec53842_1252_1_20994 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 136) ec53842_1252_1_4198 (ec53842_1252_1_20984 s B)

@[reducible] noncomputable def ec53842_1252_1_20995 :
    Nat → Nat → Nat → Nat.Primes → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3310089766545638466850400064921246918579400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3310089766545638466850400064921246918579400) ec53842_1252_1_4935) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3310089766545638466850400064921246918579400) ec53842_1252_1_4935 (ec53842_1252_1_12342 s) (ec53842_1252_1_20978 c k s p B)

@[reducible] noncomputable def ec53842_1252_1_20997 :
    Nat → Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 87150978765690771357622953620276300) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 87150978765690771357622953620276300) ec53842_1252_1_4270) :=
  fun (k s : Nat) (p : Nat.Primes) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 87150978765690771357622953620276300) ec53842_1252_1_4270 (ec53842_1252_1_13028 s) (ec53842_1252_1_20977 k s p)

@[reducible] noncomputable def ec53842_1252_1_21009 :
    Nat → Nat → Nat → Nat.Primes → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1773580496000225252146077836982722630556514133200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_4533) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_4533 (ec53842_1252_1_11914 s) (ec53842_1252_1_20980 c k s p B)

@[reducible] noncomputable def ec53842_1252_1_21011 :
    Nat → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3600127704648171500445806374896543088) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3600127704648171500445806374896543088) ec53842_1252_1_5724) :=
  fun (k s : Nat) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3600127704648171500445806374896543088) ec53842_1252_1_5724 (ec53842_1252_1_12128 s) (ec53842_1252_1_20983 k s B)

@[reducible] noncomputable def ec53842_1252_1_21015 :
    Nat → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 332124457259796103210141292332005772000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 332124457259796103210141292332005772000) ec53842_1252_1_5205) :=
  fun (k s : Nat) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 332124457259796103210141292332005772000) ec53842_1252_1_5205 (ec53842_1252_1_12128 s) (ec53842_1252_1_20982 k s B)

@[reducible] noncomputable def ec53842_1252_1_21017 :
    Nat → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (k s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 332124457259796103210141292332006181200) ec53842_1252_1_5676 (ec53842_1252_1_20992 k s B)

@[reducible] noncomputable def ec53842_1252_1_21019 :
    Nat → Nat → Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 142750238123025875016552055780012) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 142750238123025875016552055780012) ec53842_1252_1_4200) :=
  fun (c k s : Nat) (p : Nat.Primes) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 142750238123025875016552055780012) ec53842_1252_1_4200 (ec53842_1252_1_11886 s) (ec53842_1252_1_20981 c k s p)

@[reducible] noncomputable def ec53842_1252_1_21022 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 176) ec53842_1252_1_3030 (ec53842_1252_1_20991 s p)

@[reducible] noncomputable def ec53842_1252_1_21033 :
    Nat → Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 13611192907819111256651340604668876161527200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13611192907819111256651340604668876161527200) ec53842_1252_1_4577) :=
  fun (k s : Nat) (p : Nat.Primes) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 13611192907819111256651340604668876161527200) ec53842_1252_1_4577 (ec53842_1252_1_12135 s) (ec53842_1252_1_20986 k s p)

@[reducible] noncomputable def ec53842_1252_1_21043 :
    Nat → Nat → Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1267650598173055508220557280457523300) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1267650598173055508220557280457523300) ec53842_1252_1_3659) :=
  fun (c k s : Nat) (p : Nat.Primes) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1267650598173055508220557280457523300) ec53842_1252_1_3659 (ec53842_1252_1_12098 s) (ec53842_1252_1_20989 c k s p)

@[reducible] noncomputable def ec53842_1252_1_21044 :
    Nat → Nat → Nat → Nat.Primes → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6247538564456075083043115016763868285252403200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6247538564456075083043115016763868285252403200) ec53842_1252_1_4803) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6247538564456075083043115016763868285252403200) ec53842_1252_1_4803 (ec53842_1252_1_11881 s) (ec53842_1252_1_20990 c k s p B)

@[reducible] noncomputable def ec53842_1252_1_21048 :
    Nat → Nat → Nat.Primes → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 104) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 104) ec53842_1252_1_3237) :=
  fun (c s : Nat) (p : Nat.Primes) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 104) ec53842_1252_1_3237 (ec53842_1252_1_20345 c s p) (ec53842_1252_1_20916 c s p B)

@[reducible] noncomputable def ec53842_1252_1_21051 :
    Nat → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (k s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3600127704648171500445806374896543088) ec53842_1252_1_5779 (ec53842_1252_1_21011 k s B)

@[reducible] noncomputable def ec53842_1252_1_21052 :
    Nat → Nat → Nat → Nat.Primes → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3310089766545638466850400064921246918579400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3310089766545638466850400064921246918579400) ec53842_1252_1_5115) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3310089766545638466850400064921246918579400) ec53842_1252_1_5115 (ec53842_1252_1_12272 s) (ec53842_1252_1_20995 c k s p B)

@[reducible] noncomputable def ec53842_1252_1_21062 :
    Nat → Nat → Nat → Nat.Primes → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 190658605344196358897279427811492541235300) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 190658605344196358897279427811492541235300) ec53842_1252_1_3898) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 190658605344196358897279427811492541235300) ec53842_1252_1_3898 (ec53842_1252_1_20332 s p) (ec53842_1252_1_20927 c k s p B)

@[reducible] noncomputable def ec53842_1252_1_21066 :
    Nat → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 332124457259796103210141292332005772000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 332124457259796103210141292332005772000) ec53842_1252_1_5452) :=
  fun (k s : Nat) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 332124457259796103210141292332005772000) ec53842_1252_1_5452 (ec53842_1252_1_11878 s) (ec53842_1252_1_21015 k s B)

@[reducible] noncomputable def ec53842_1252_1_21067 :
    Nat → Nat → Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (c k s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1267650598173055508220557280457523300) ec53842_1252_1_3805 (ec53842_1252_1_21043 c k s p)

@[reducible] noncomputable def ec53842_1252_1_21071 :
    Nat → Nat → Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 142750238123025875016552055780012) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 142750238123025875016552055780012) ec53842_1252_1_4483) :=
  fun (c k s : Nat) (p : Nat.Primes) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 142750238123025875016552055780012) ec53842_1252_1_4483 (ec53842_1252_1_12098 s) (ec53842_1252_1_21019 c k s p)

@[reducible] noncomputable def ec53842_1252_1_21082 :
    Nat → Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 13611192907819111256651340604668876161527200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13611192907819111256651340604668876161527200) ec53842_1252_1_4845) :=
  fun (k s : Nat) (p : Nat.Primes) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 13611192907819111256651340604668876161527200) ec53842_1252_1_4845 (ec53842_1252_1_11835 s) (ec53842_1252_1_21033 k s p)

@[reducible] noncomputable def ec53842_1252_1_21086 :
    Nat → Nat → Nat.Primes → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (c s : Nat) (p : Nat.Primes) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 104) ec53842_1252_1_3530 (ec53842_1252_1_21048 c s p B)

@[reducible] noncomputable def ec53842_1252_1_21096 :
    Nat → Nat → Nat → Nat.Primes → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6247538564456075083043115016763868285252403200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6247538564456075083043115016763868285252403200) ec53842_1252_1_4919) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6247538564456075083043115016763868285252403200) ec53842_1252_1_4919 (ec53842_1252_1_12299 s) (ec53842_1252_1_21044 c k s p B)

@[reducible] noncomputable def ec53842_1252_1_21100 :
    Nat → Nat → Nat → Nat.Primes → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3310089766545638466850400064921246918579400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3310089766545638466850400064921246918579400) ec53842_1252_1_5258) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3310089766545638466850400064921246918579400) ec53842_1252_1_5258 (ec53842_1252_1_12288 s) (ec53842_1252_1_21052 c k s p B)

@[reducible] noncomputable def ec53842_1252_1_21101 :
    Nat → Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20763508359450288047528906652204634295600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20763508359450288047528906652204634295600) ec53842_1252_1_3647) :=
  fun (k s : Nat) (p : Nat.Primes) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20763508359450288047528906652204634295600) ec53842_1252_1_3647 (ec53842_1252_1_20277 s p) (ec53842_1252_1_20967 k s p)

@[reducible] noncomputable def ec53842_1252_1_21103 :
    Nat → Nat → Nat → Nat.Primes → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 190658605344196358897279427811492541235300) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 190658605344196358897279427811492541235300) ec53842_1252_1_4000) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 190658605344196358897279427811492541235300) ec53842_1252_1_4000 (ec53842_1252_1_12098 s) (ec53842_1252_1_21062 c k s p B)

@[reducible] noncomputable def ec53842_1252_1_21104 :
    Nat → Nat → Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 142750238123025875016552055780012) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 142750238123025875016552055780012) ec53842_1252_1_4649) :=
  fun (c k s : Nat) (p : Nat.Primes) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 142750238123025875016552055780012) ec53842_1252_1_4649 (ec53842_1252_1_12215 s) (ec53842_1252_1_21071 c k s p)

@[reducible] noncomputable def ec53842_1252_1_21105 :
    Nat → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 332124457259796103210141292332005772000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 332124457259796103210141292332005772000) ec53842_1252_1_5481) :=
  fun (k s : Nat) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 332124457259796103210141292332005772000) ec53842_1252_1_5481 (ec53842_1252_1_12466 s) (ec53842_1252_1_21066 k s B)

@[reducible] noncomputable def ec53842_1252_1_21107 :
    Nat → Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 13611192907819111256651340604668876161527200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13611192907819111256651340604668876161527200) ec53842_1252_1_4961) :=
  fun (k s : Nat) (p : Nat.Primes) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 13611192907819111256651340604668876161527200) ec53842_1252_1_4961 (ec53842_1252_1_11868 s) (ec53842_1252_1_21082 k s p)

@[reducible] noncomputable def ec53842_1252_1_21109 :
    Nat → Nat → Nat → Nat.Primes → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6247538564456075083043115016763868285252403200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6247538564456075083043115016763868285252403200) ec53842_1252_1_5089) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6247538564456075083043115016763868285252403200) ec53842_1252_1_5089 (ec53842_1252_1_11878 s) (ec53842_1252_1_21096 c k s p B)

@[reducible] noncomputable def ec53842_1252_1_21110 :
    Nat → Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 87150978765690771357622953620276300) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 87150978765690771357622953620276300) ec53842_1252_1_4466) :=
  fun (k s : Nat) (p : Nat.Primes) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 87150978765690771357622953620276300) ec53842_1252_1_4466 (ec53842_1252_1_20096 s p) (ec53842_1252_1_20997 k s p)

@[reducible] noncomputable def ec53842_1252_1_21112 :
    Nat → Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (k s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 13611192907819111256651340604668876161527200) ec53842_1252_1_5074 (ec53842_1252_1_21107 k s p)

@[reducible] noncomputable def ec53842_1252_1_21116 :
    Nat → Nat → Nat → Nat.Primes → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 190658605344196358897279427811492541235300) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 190658605344196358897279427811492541235300) ec53842_1252_1_4291) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 190658605344196358897279427811492541235300) ec53842_1252_1_4291 (ec53842_1252_1_12278 s) (ec53842_1252_1_21103 c k s p B)

@[reducible] noncomputable def ec53842_1252_1_21117 :
    Nat → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 332124457259796103210141292332005772000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 332124457259796103210141292332005772000) ec53842_1252_1_5699) :=
  fun (k s : Nat) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 332124457259796103210141292332005772000) ec53842_1252_1_5699 ec53842_1252_1_3009 (ec53842_1252_1_21105 k s B)

@[reducible] noncomputable def ec53842_1252_1_21122 :
    Nat → Nat → Nat → Nat.Primes → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1951035452224365405039452209157621699911154500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1951035452224365405039452209157621699911154500) ec53842_1252_1_3947) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1951035452224365405039452209157621699911154500) ec53842_1252_1_3947 (ec53842_1252_1_20493 c s p B) (ec53842_1252_1_20935 c k s p B)

@[reducible] noncomputable def ec53842_1252_1_21131 :
    Nat → Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 87150978765690771357622953620276300) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 87150978765690771357622953620276300) ec53842_1252_1_4617) :=
  fun (k s : Nat) (p : Nat.Primes) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 87150978765690771357622953620276300) ec53842_1252_1_4617 (ec53842_1252_1_12512 s) (ec53842_1252_1_21110 k s p)

@[reducible] noncomputable def ec53842_1252_1_21132 :
    Nat → Nat → Nat → Nat.Primes → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6247538564456075083043115016763868285252403200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6247538564456075083043115016763868285252403200) ec53842_1252_1_5226) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6247538564456075083043115016763868285252403200) ec53842_1252_1_5226 (ec53842_1252_1_12120 s) (ec53842_1252_1_21109 c k s p B)

@[reducible] noncomputable def ec53842_1252_1_21134 :
    Nat → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (k s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 332124457259796103210141292332005772000) ec53842_1252_1_5831 (ec53842_1252_1_21117 k s B)

@[reducible] noncomputable def ec53842_1252_1_21140 :
    Nat → Nat → Nat → Nat.Primes → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1773580496000225252146077836982722630556514133200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_4755) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_4755 (ec53842_1252_1_20259 c s p) (ec53842_1252_1_21009 c k s p B)

@[reducible] noncomputable def ec53842_1252_1_21143 :
    Nat → Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20763508359450288047528906652204634295600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20763508359450288047528906652204634295600) ec53842_1252_1_3946) :=
  fun (k s : Nat) (p : Nat.Primes) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20763508359450288047528906652204634295600) ec53842_1252_1_3946 (ec53842_1252_1_19923 s p) (ec53842_1252_1_21101 k s p)

@[reducible] noncomputable def ec53842_1252_1_21149 :
    Nat → Nat → Nat → Nat.Primes → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 142750238123025875016552055780012) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 142750238123025875016552055780012) ec53842_1252_1_4809) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 142750238123025875016552055780012) ec53842_1252_1_4809 (ec53842_1252_1_19837 s B) (ec53842_1252_1_21104 c k s p)

@[reducible] noncomputable def ec53842_1252_1_21152 :
    Nat → Nat → Nat → Nat.Primes → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 190658605344196358897279427811492541235300) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 190658605344196358897279427811492541235300) ec53842_1252_1_4449) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 190658605344196358897279427811492541235300) ec53842_1252_1_4449 (ec53842_1252_1_614 c) (ec53842_1252_1_21116 c k s p B)

@[reducible] noncomputable def ec53842_1252_1_21156 :
    Nat → Nat → Nat → Nat.Primes → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3310089766545638466850400064921246918579400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3310089766545638466850400064921246918579400) ec53842_1252_1_5376) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3310089766545638466850400064921246918579400) ec53842_1252_1_5376 (ec53842_1252_1_20078 s B) (ec53842_1252_1_21100 c k s p B)

@[reducible] noncomputable def ec53842_1252_1_21157 :
    Nat → Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 87150978765690771357622953620276300) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 87150978765690771357622953620276300) ec53842_1252_1_4753) :=
  fun (k s : Nat) (p : Nat.Primes) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 87150978765690771357622953620276300) ec53842_1252_1_4753 (ec53842_1252_1_12166 s) (ec53842_1252_1_21131 k s p)

@[reducible] noncomputable def ec53842_1252_1_21169 :
    Nat → Nat → Nat → Nat.Primes → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 142750238123025875016552055780012) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 142750238123025875016552055780012) ec53842_1252_1_5008) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 142750238123025875016552055780012) ec53842_1252_1_5008 (ec53842_1252_1_19754 B) (ec53842_1252_1_21149 c k s p B)

@[reducible] noncomputable def ec53842_1252_1_21180 :
    Nat → Nat → Nat → Nat.Primes → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3310089766545638466850400064921246918579400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3310089766545638466850400064921246918579400) ec53842_1252_1_5510) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3310089766545638466850400064921246918579400) ec53842_1252_1_5510 (ec53842_1252_1_11923 s) (ec53842_1252_1_21156 c k s p B)

@[reducible] noncomputable def ec53842_1252_1_21183 :
    Nat → Nat → Nat → Nat.Primes → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 142750238123025875016552055780012) ec53842_1252_1_5119 (ec53842_1252_1_21169 c k s p B)

@[reducible] noncomputable def ec53842_1252_1_21185 :
    Nat → Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 87150978765690771357622953620276300) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 87150978765690771357622953620276300) ec53842_1252_1_5007) :=
  fun (k s : Nat) (p : Nat.Primes) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 87150978765690771357622953620276300) ec53842_1252_1_5007 (ec53842_1252_1_12135 s) (ec53842_1252_1_21157 k s p)

@[reducible] noncomputable def ec53842_1252_1_21194 :
    Nat → Nat → Nat → Nat.Primes → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6247538564456075083043115016763868285252403200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6247538564456075083043115016763868285252403200) ec53842_1252_1_5436) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6247538564456075083043115016763868285252403200) ec53842_1252_1_5436 (ec53842_1252_1_19956 s B) (ec53842_1252_1_21132 c k s p B)

@[reducible] noncomputable def ec53842_1252_1_21200 :
    Nat → Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (k s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 87150978765690771357622953620276300) ec53842_1252_1_5162 (ec53842_1252_1_21185 k s p)

@[reducible] noncomputable def ec53842_1252_1_21206 :
    Nat → Nat → Nat → Nat.Primes → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1951035452224365405039452209157621699911154500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1951035452224365405039452209157621699911154500) ec53842_1252_1_4099) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1951035452224365405039452209157621699911154500) ec53842_1252_1_4099 (ec53842_1252_1_20150 c s B) (ec53842_1252_1_21122 c k s p B)

@[reducible] noncomputable def ec53842_1252_1_21213 :
    Nat → Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20763508359450288047528906652204634295600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20763508359450288047528906652204634295600) ec53842_1252_1_4104) :=
  fun (k s : Nat) (p : Nat.Primes) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20763508359450288047528906652204634295600) ec53842_1252_1_4104 (ec53842_1252_1_20061 s p) (ec53842_1252_1_21143 k s p)

@[reducible] noncomputable def ec53842_1252_1_21215 :
    Nat → Nat → Nat → Nat.Primes → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3310089766545638466850400064921246918579400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3310089766545638466850400064921246918579400) ec53842_1252_1_5678) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3310089766545638466850400064921246918579400) ec53842_1252_1_5678 (ec53842_1252_1_11868 s) (ec53842_1252_1_21180 c k s p B)

@[reducible] noncomputable def ec53842_1252_1_21216 :
    Nat → Nat → Nat → Nat.Primes → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1773580496000225252146077836982722630556514133200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_4970) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_4970 (ec53842_1252_1_20054 s B) (ec53842_1252_1_21140 c k s p B)

@[reducible] noncomputable def ec53842_1252_1_21221 :
    Nat → Nat → Nat → Nat.Primes → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 190658605344196358897279427811492541235300) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 190658605344196358897279427811492541235300) ec53842_1252_1_4655) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 190658605344196358897279427811492541235300) ec53842_1252_1_4655 (ec53842_1252_1_20054 s B) (ec53842_1252_1_21152 c k s p B)

@[reducible] noncomputable def ec53842_1252_1_21222 :
    Nat → Nat → Nat → Nat.Primes → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6247538564456075083043115016763868285252403200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6247538564456075083043115016763868285252403200) ec53842_1252_1_5537) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6247538564456075083043115016763868285252403200) ec53842_1252_1_5537 (ec53842_1252_1_12342 s) (ec53842_1252_1_21194 c k s p B)

@[reducible] noncomputable def ec53842_1252_1_21228 :
    Nat → Nat → Nat → Nat.Primes → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3310089766545638466850400064921246918579400) ec53842_1252_1_5827 (ec53842_1252_1_21215 c k s p B)

@[reducible] noncomputable def ec53842_1252_1_21240 :
    Nat → Nat → Nat → Nat.Primes → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1773580496000225252146077836982722630556514133200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_5086) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_5086 (ec53842_1252_1_12215 s) (ec53842_1252_1_21216 c k s p B)

@[reducible] noncomputable def ec53842_1252_1_21241 :
    Nat → Nat → Nat → Nat.Primes → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6247538564456075083043115016763868285252403200) ec53842_1252_1_5732 (ec53842_1252_1_21222 c k s p B)

@[reducible] noncomputable def ec53842_1252_1_21244 :
    Nat → Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20763508359450288047528906652204634295600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20763508359450288047528906652204634295600) ec53842_1252_1_4301) :=
  fun (k s : Nat) (p : Nat.Primes) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20763508359450288047528906652204634295600) ec53842_1252_1_4301 (ec53842_1252_1_11878 s) (ec53842_1252_1_21213 k s p)

@[reducible] noncomputable def ec53842_1252_1_21247 :
    Nat → Nat → Nat → Nat.Primes → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 190658605344196358897279427811492541235300) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 190658605344196358897279427811492541235300) ec53842_1252_1_4833) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 190658605344196358897279427811492541235300) ec53842_1252_1_4833 (ec53842_1252_1_11881 s) (ec53842_1252_1_21221 c k s p B)

@[reducible] noncomputable def ec53842_1252_1_21260 :
    Nat → Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20763508359450288047528906652204634295600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20763508359450288047528906652204634295600) ec53842_1252_1_4348) :=
  fun (k s : Nat) (p : Nat.Primes) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20763508359450288047528906652204634295600) ec53842_1252_1_4348 (ec53842_1252_1_12209 s) (ec53842_1252_1_21244 k s p)

@[reducible] noncomputable def ec53842_1252_1_21263 :
    Nat → Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20763508359450288047528906652204634295600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20763508359450288047528906652204634295600) ec53842_1252_1_4571) :=
  fun (k s : Nat) (p : Nat.Primes) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20763508359450288047528906652204634295600) ec53842_1252_1_4571 (ec53842_1252_1_12281 s) (ec53842_1252_1_21260 k s p)

@[reducible] noncomputable def ec53842_1252_1_21266 :
    Nat → Nat → Nat → Nat.Primes → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 190658605344196358897279427811492541235300) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 190658605344196358897279427811492541235300) ec53842_1252_1_4965) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 190658605344196358897279427811492541235300) ec53842_1252_1_4965 (ec53842_1252_1_20065 s p) (ec53842_1252_1_21247 c k s p B)

@[reducible] noncomputable def ec53842_1252_1_21267 :
    Nat → Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20763508359450288047528906652204634295600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20763508359450288047528906652204634295600) ec53842_1252_1_4754) :=
  fun (k s : Nat) (p : Nat.Primes) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20763508359450288047528906652204634295600) ec53842_1252_1_4754 (ec53842_1252_1_12080 s) (ec53842_1252_1_21263 k s p)

@[reducible] noncomputable def ec53842_1252_1_21269 :
    Nat → Nat → Nat → Nat.Primes → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1773580496000225252146077836982722630556514133200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_5242) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_5242 (ec53842_1252_1_20182 c s p) (ec53842_1252_1_21240 c k s p B)

@[reducible] noncomputable def ec53842_1252_1_21270 :
    Nat → Nat → Nat → Nat.Primes → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1951035452224365405039452209157621699911154500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1951035452224365405039452209157621699911154500) ec53842_1252_1_4293) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1951035452224365405039452209157621699911154500) ec53842_1252_1_4293 (ec53842_1252_1_20332 s p) (ec53842_1252_1_21206 c k s p B)

@[reducible] noncomputable def ec53842_1252_1_21272 :
    Nat → Nat → Nat → Nat.Primes → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 190658605344196358897279427811492541235300) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 190658605344196358897279427811492541235300) ec53842_1252_1_5055) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 190658605344196358897279427811492541235300) ec53842_1252_1_5055 (ec53842_1252_1_11878 s) (ec53842_1252_1_21266 c k s p B)

@[reducible] noncomputable def ec53842_1252_1_21273 :
    Nat → Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20763508359450288047528906652204634295600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20763508359450288047528906652204634295600) ec53842_1252_1_4947) :=
  fun (k s : Nat) (p : Nat.Primes) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20763508359450288047528906652204634295600) ec53842_1252_1_4947 (ec53842_1252_1_12219 s) (ec53842_1252_1_21267 k s p)

@[reducible] noncomputable def ec53842_1252_1_21276 :
    Nat → Nat → Nat → Nat.Primes → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1951035452224365405039452209157621699911154500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1951035452224365405039452209157621699911154500) ec53842_1252_1_4373) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1951035452224365405039452209157621699911154500) ec53842_1252_1_4373 (ec53842_1252_1_12080 s) (ec53842_1252_1_21270 c k s p B)

@[reducible] noncomputable def ec53842_1252_1_21289 :
    Nat → Nat → Nat → Nat.Primes → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 190658605344196358897279427811492541235300) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 190658605344196358897279427811492541235300) ec53842_1252_1_5204) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 190658605344196358897279427811492541235300) ec53842_1252_1_5204 (ec53842_1252_1_12120 s) (ec53842_1252_1_21272 c k s p B)

@[reducible] noncomputable def ec53842_1252_1_21292 :
    Nat → Nat → Nat → Nat.Primes → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1773580496000225252146077836982722630556514133200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_5403) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_5403 (ec53842_1252_1_19837 s B) (ec53842_1252_1_21269 c k s p B)

@[reducible] noncomputable def ec53842_1252_1_21295 :
    Nat → Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20763508359450288047528906652204634295600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20763508359450288047528906652204634295600) ec53842_1252_1_5069) :=
  fun (k s : Nat) (p : Nat.Primes) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20763508359450288047528906652204634295600) ec53842_1252_1_5069 (ec53842_1252_1_11838 s) (ec53842_1252_1_21273 k s p)

@[reducible] noncomputable def ec53842_1252_1_21297 :
    Nat → Nat → Nat → Nat.Primes → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1951035452224365405039452209157621699911154500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1951035452224365405039452209157621699911154500) ec53842_1252_1_4620) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1951035452224365405039452209157621699911154500) ec53842_1252_1_4620 (ec53842_1252_1_12219 s) (ec53842_1252_1_21276 c k s p B)

@[reducible] noncomputable def ec53842_1252_1_21302 :
    Nat → Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (k s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20763508359450288047528906652204634295600) ec53842_1252_1_5281 (ec53842_1252_1_21295 k s p)

@[reducible] noncomputable def ec53842_1252_1_21313 :
    Nat → Nat → Nat → Nat.Primes → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1773580496000225252146077836982722630556514133200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_5544) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_5544 (ec53842_1252_1_19754 B) (ec53842_1252_1_21292 c k s p B)

@[reducible] noncomputable def ec53842_1252_1_21315 :
    Nat → Nat → Nat → Nat.Primes → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1951035452224365405039452209157621699911154500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1951035452224365405039452209157621699911154500) ec53842_1252_1_4814) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1951035452224365405039452209157621699911154500) ec53842_1252_1_4814 (ec53842_1252_1_11838 s) (ec53842_1252_1_21297 c k s p B)

@[reducible] noncomputable def ec53842_1252_1_21321 :
    Nat → Nat → Nat → Nat.Primes → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 190658605344196358897279427811492541235300) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 190658605344196358897279427811492541235300) ec53842_1252_1_5359) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 190658605344196358897279427811492541235300) ec53842_1252_1_5359 (ec53842_1252_1_19956 s B) (ec53842_1252_1_21289 c k s p B)

end Engine

end OAI.NumberTheory.Transcendence.LoopD
end


