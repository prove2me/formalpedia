-- Prove2me | Definitions.hex_ac.hex_9f.Def_OAIQ840LP013
-- name    : OAIQ840LP013
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-15T14:37:51.693379+00:00
-- url     : https://prove2.me/theorems/ac9fec2f-2acb-50f1-98e4-afaa823993a3
-- title:
--   Definitions bundle OAIQ840LP013 of the split of OpenAI, The conjectures of Leopoldt and Gross-Kuz'min
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.Transcendence.PadicLogarithms.algebraicIndependent_logarithms`, `OAI.NumberTheory.Transcendence.PadicLogarithms.logarithmRelationIdeal`, `OAI.NumberTheory.Transcendence.PadicLogarithms.logarithmMeasure`, `OAI.NumberTheory.Transcendence.PadicLogarithms.fourExponentials`, `OAI.NumberTheory.Transcendence.PadicLogarithms.leopoldt` and `OAI.NumberTheory.Transcendence.PadicLogarithms.grossKuzmin_localNormLog`, carved from OpenAI's openai/math development (OpenAI, *The conjectures of Leopoldt and Gross-Kuz'min*, OpenAI Math Release, December 11, 2026, result family 382, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 2480 declarations of OpenAI's Lean: 2480 definitions. The definitions and types are `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_10779`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_10780`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_10781`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_10782`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_10785`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_10787`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_10788`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_10795`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_10797`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_10801`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_10802`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_10805`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_10806`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_10809`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_10810`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_10812`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_10819`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_10822`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_10823`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_10826`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_10832`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_10834`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_10836`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_10839`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_10841`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_10844`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_10846`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_10847`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_10851`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_10853`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_10855`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_10859`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_10864`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_10866`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_10868`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_10873`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_10874`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_10877`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_10880`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_10881` and 2440 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`Transcendence_MixedTate_LoopD_Scales`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/MixedTate/LoopD/Scales.lean).
--
--   **Imports.** It imports the bundles `OAIQ840LP010` and `OAIQ840LP011` of this split.
--
--   **Imported by** (directly, in this split): the bundle `OAIQ840LP015`.
-- source:
--   OpenAI, The conjectures of Leopoldt and Gross-Kuz'min, OpenAI Math Release, December 11, 2026, https://github.com/openai/math (result family 382; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/The-conjectures-of-Leopoldt-and-Gross-Kuzmin-December-11-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/NumberTheory at commit 0a7d702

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
import Definitions.hex_b1.hex_9e.Def_OAIQ840LP010
import Definitions.hex_8e.hex_68.Def_OAIQ840LP011

section
-- module Solutions.OAIQ840LP.Transcendence_MixedTate_LoopD_Scales
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.isAlgebraic_algebraicClosure_rat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Scalar bookkeeping for LoopD

Uses the shared `scl` tactic to verify the rather generous scale choices.
-/

namespace OAI.NumberTheory.Transcendence.LoopD

open Mobile PolyAction MixedTate.Kalman Filter

namespace Engine

@[reducible] noncomputable def ec53842_1252_1_542 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 65970698190848) ec53842_1252_1_103

@[reducible] noncomputable def ec53842_1252_1_560 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_431

@[reducible] noncomputable def ec53842_1252_1_565 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_543

@[reducible] noncomputable def ec53842_1252_1_571 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_412

@[reducible] noncomputable def ec53842_1252_1_580 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_483

@[reducible] noncomputable def ec53842_1252_1_597 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_382

@[reducible] noncomputable def ec53842_1252_1_645 :
    Nat :=
  ec53842_1252_1_606 (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_683 :
    Nat :=
  ec53842_1252_1_597 (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_688 :
    Nat :=
  ec53842_1252_1_560 (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_699 :
    Nat :=
  ec53842_1252_1_610 (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_706 :
    Nat :=
  ec53842_1252_1_565 (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_741 :
    Nat :=
  ec53842_1252_1_594 (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_761 :
    Nat :=
  ec53842_1252_1_571 (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_785 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 65970698190848) ec53842_1252_1_542

@[reducible] noncomputable def ec53842_1252_1_840 :
    Nat :=
  ec53842_1252_1_580 (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_878 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_652

@[reducible] noncomputable def ec53842_1252_1_883 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_736

@[reducible] noncomputable def ec53842_1252_1_915 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_671

@[reducible] noncomputable def ec53842_1252_1_922 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_735

@[reducible] noncomputable def ec53842_1252_1_932 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_785

@[reducible] noncomputable def ec53842_1252_1_946 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_687

@[reducible] noncomputable def ec53842_1252_1_948 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_765

@[reducible] noncomputable def ec53842_1252_1_968 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_785

@[reducible] noncomputable def ec53842_1252_1_971 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_658

@[reducible] noncomputable def ec53842_1252_1_974 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_710

@[reducible] noncomputable def ec53842_1252_1_975 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_682

@[reducible] noncomputable def ec53842_1252_1_977 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_667

@[reducible] noncomputable def ec53842_1252_1_1102 :
    Nat :=
  ec53842_1252_1_946 (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_1107 :
    Nat :=
  ec53842_1252_1_971 (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_1116 :
    Nat :=
  ec53842_1252_1_565 ec53842_1252_1_75

@[reducible] noncomputable def ec53842_1252_1_1128 :
    Nat :=
  ec53842_1252_1_580 ec53842_1252_1_193

@[reducible] noncomputable def ec53842_1252_1_1139 :
    Nat :=
  Nat.mul (nat_lit 69) ec53842_1252_1_683

@[reducible] noncomputable def ec53842_1252_1_1147 :
    Nat :=
  Nat.mul (nat_lit 6118537202798053708614940491775) ec53842_1252_1_761

@[reducible] noncomputable def ec53842_1252_1_1172 :
    Nat :=
  Nat.add (nat_lit 0) ec53842_1252_1_741

@[reducible] noncomputable def ec53842_1252_1_1179 :
    Nat :=
  ec53842_1252_1_619 ec53842_1252_1_85

@[reducible] noncomputable def ec53842_1252_1_1183 :
    Nat :=
  Nat.add (nat_lit 0) ec53842_1252_1_688

@[reducible] noncomputable def ec53842_1252_1_1184 :
    Nat :=
  ec53842_1252_1_977 (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_1198 :
    Nat :=
  Nat.add (nat_lit 0) ec53842_1252_1_645

@[reducible] noncomputable def ec53842_1252_1_1200 :
    Nat :=
  ec53842_1252_1_974 (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_1205 :
    Nat :=
  ec53842_1252_1_968 (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_1206 :
    Nat :=
  ec53842_1252_1_975 (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_1208 :
    Nat :=
  Nat.add (nat_lit 0) ec53842_1252_1_699

@[reducible] noncomputable def ec53842_1252_1_1212 :
    Nat :=
  ec53842_1252_1_626 ec53842_1252_1_111

@[reducible] noncomputable def ec53842_1252_1_1216 :
    Nat :=
  ec53842_1252_1_915 (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_1220 :
    Nat :=
  ec53842_1252_1_878 (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_1223 :
    Nat :=
  Nat.add (nat_lit 0) ec53842_1252_1_706

@[reducible] noncomputable def ec53842_1252_1_1226 :
    Nat :=
  ec53842_1252_1_560 ec53842_1252_1_111

@[reducible] noncomputable def ec53842_1252_1_1232 :
    Nat :=
  Nat.add (nat_lit 0) ec53842_1252_1_840

@[reducible] noncomputable def ec53842_1252_1_1241 :
    Nat :=
  ec53842_1252_1_932 (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_1263 :
    Nat :=
  ec53842_1252_1_948 (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_1297 :
    Nat :=
  ec53842_1252_1_922 (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_1298 :
    Nat :=
  ec53842_1252_1_617 ec53842_1252_1_62

@[reducible] noncomputable def ec53842_1252_1_1312 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_1303

@[reducible] noncomputable def ec53842_1252_1_1316 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_1303

@[reducible] noncomputable def ec53842_1252_1_1318 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_1041

@[reducible] noncomputable def ec53842_1252_1_1334 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_1060

@[reducible] noncomputable def ec53842_1252_1_1338 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_1041

@[reducible] noncomputable def ec53842_1252_1_1347 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_1034

@[reducible] noncomputable def ec53842_1252_1_1350 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_1060

@[reducible] noncomputable def ec53842_1252_1_1351 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_1034

@[reducible] noncomputable def ec53842_1252_1_1378 :
    Nat :=
  Nat.add ec53842_1252_1_1037 (nat_lit 0)

@[reducible] noncomputable def ec53842_1252_1_1382 :
    Nat :=
  Nat.mul (nat_lit 297) ec53842_1252_1_1051

@[reducible] noncomputable def ec53842_1252_1_1403 :
    Nat :=
  ec53842_1252_1_1350 (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_1404 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec53842_1252_1_1038

@[reducible] noncomputable def ec53842_1252_1_1432 :
    Nat :=
  ec53842_1252_1_971 ec53842_1252_1_264

@[reducible] noncomputable def ec53842_1252_1_1433 :
    Nat :=
  Nat.mul (nat_lit 137437904896) ec53842_1252_1_1030

@[reducible] noncomputable def ec53842_1252_1_1436 :
    Nat :=
  ec53842_1252_1_1318 (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_1450 :
    Nat :=
  Nat.mul (nat_lit 100) ec53842_1252_1_1226

@[reducible] noncomputable def ec53842_1252_1_1460 :
    Nat :=
  ec53842_1252_1_1334 (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_1470 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec53842_1252_1_1184

@[reducible] noncomputable def ec53842_1252_1_1485 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec53842_1252_1_1200

@[reducible] noncomputable def ec53842_1252_1_1488 :
    Nat :=
  Nat.mul (nat_lit 687189524480000) ec53842_1252_1_1042

@[reducible] noncomputable def ec53842_1252_1_1499 :
    Nat :=
  Nat.mul (nat_lit 100) ec53842_1252_1_1032

@[reducible] noncomputable def ec53842_1252_1_1507 :
    Nat :=
  ec53842_1252_1_977 ec53842_1252_1_113

@[reducible] noncomputable def ec53842_1252_1_1510 :
    Nat :=
  Nat.add (nat_lit 0) ec53842_1252_1_1200

@[reducible] noncomputable def ec53842_1252_1_1511 :
    Nat :=
  ec53842_1252_1_950 ec53842_1252_1_10

@[reducible] noncomputable def ec53842_1252_1_1513 :
    Nat :=
  Nat.mul (nat_lit 2097152) ec53842_1252_1_1263

@[reducible] noncomputable def ec53842_1252_1_1521 :
    Nat :=
  ec53842_1252_1_862 ec53842_1252_1_12

@[reducible] noncomputable def ec53842_1252_1_1523 :
    Nat :=
  ec53842_1252_1_975 ec53842_1252_1_276

@[reducible] noncomputable def ec53842_1252_1_1529 :
    Nat :=
  Nat.mul (nat_lit 10) ec53842_1252_1_1116

@[reducible] noncomputable def ec53842_1252_1_1539 :
    Nat :=
  ec53842_1252_1_1338 (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_1554 :
    Nat :=
  Nat.mul (nat_lit 712291477573808947200) ec53842_1252_1_1029

@[reducible] noncomputable def ec53842_1252_1_1559 :
    Nat :=
  ec53842_1252_1_882 ec53842_1252_1_264

@[reducible] noncomputable def ec53842_1252_1_1564 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec53842_1252_1_1102

@[reducible] noncomputable def ec53842_1252_1_1573 :
    Nat :=
  ec53842_1252_1_974 ec53842_1252_1_265

@[reducible] noncomputable def ec53842_1252_1_1576 :
    Nat :=
  ec53842_1252_1_962 ec53842_1252_1_265

@[reducible] noncomputable def ec53842_1252_1_1581 :
    Nat :=
  ec53842_1252_1_1347 (nat_lit 1)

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

@[reducible] noncomputable def ec53842_1252_1_1620 :
    Nat :=
  Nat.mul (nat_lit 6118537202798053708614940491776) ec53842_1252_1_1064

@[reducible] noncomputable def ec53842_1252_1_1621 :
    Nat :=
  ec53842_1252_1_986 ec53842_1252_1_276

@[reducible] noncomputable def ec53842_1252_1_1629 :
    Nat :=
  ec53842_1252_1_909 ec53842_1252_1_167

@[reducible] noncomputable def ec53842_1252_1_1634 :
    Nat :=
  Nat.add (nat_lit 0) ec53842_1252_1_1037

@[reducible] noncomputable def ec53842_1252_1_1636 :
    Nat :=
  Nat.mul (nat_lit 1450710983537555008389119993) ec53842_1252_1_1067

@[reducible] noncomputable def ec53842_1252_1_1642 :
    Nat :=
  ec53842_1252_1_947 ec53842_1252_1_231

@[reducible] noncomputable def ec53842_1252_1_1688 :
    Nat :=
  ec53842_1252_1_878 ec53842_1252_1_52

@[reducible] noncomputable def ec53842_1252_1_1694 :
    Nat :=
  ec53842_1252_1_946 ec53842_1252_1_14

@[reducible] noncomputable def ec53842_1252_1_1702 :
    Nat :=
  Nat.mul (nat_lit 1048577) ec53842_1252_1_1205

@[reducible] noncomputable def ec53842_1252_1_1706 :
    Nat :=
  Nat.mul (nat_lit 18446744073709551616) ec53842_1252_1_1053

@[reducible] noncomputable def ec53842_1252_1_1707 :
    Nat :=
  ec53842_1252_1_961 ec53842_1252_1_210

@[reducible] noncomputable def ec53842_1252_1_1719 :
    Nat :=
  Nat.mul (nat_lit 46680734274277143162650624) ec53842_1252_1_1216

@[reducible] noncomputable def ec53842_1252_1_1736 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec53842_1252_1_1063

@[reducible] noncomputable def ec53842_1252_1_1740 :
    Nat :=
  Nat.mul (nat_lit 593576231311507456) ec53842_1252_1_1206

@[reducible] noncomputable def ec53842_1252_1_1755 :
    Nat :=
  Nat.mul (nat_lit 1048577) ec53842_1252_1_1200

@[reducible] noncomputable def ec53842_1252_1_1765 :
    Nat :=
  ec53842_1252_1_883 ec53842_1252_1_210

@[reducible] noncomputable def ec53842_1252_1_1767 :
    Nat :=
  ec53842_1252_1_911 ec53842_1252_1_8

@[reducible] noncomputable def ec53842_1252_1_1780 :
    Nat :=
  Nat.mul (nat_lit 9007130534215680) ec53842_1252_1_1048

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

@[reducible] noncomputable def ec53842_1252_1_1804 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 12089258196146291736575992)) ec53842_1252_1_1223

@[reducible] noncomputable def ec53842_1252_1_1808 :
    Nat :=
  ec53842_1252_1_80 ec53842_1252_1_1071

@[reducible] noncomputable def ec53842_1252_1_1815 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 6118537202798053708614940491773)) ec53842_1252_1_1031

@[reducible] noncomputable def ec53842_1252_1_1817 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 47536897508558602514894678687738)) ec53842_1252_1_1198

@[reducible] noncomputable def ec53842_1252_1_1821 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 1160598617588855897597928275965)) ec53842_1252_1_1232

@[reducible] noncomputable def ec53842_1252_1_1827 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 68)) ec53842_1252_1_1208

@[reducible] noncomputable def ec53842_1252_1_1838 :
    Nat :=
  ec53842_1252_1_899 ec53842_1252_1_472

@[reducible] noncomputable def ec53842_1252_1_1842 :
    Nat :=
  ec53842_1252_1_1338 ec53842_1252_1_257

@[reducible] noncomputable def ec53842_1252_1_1854 :
    Nat :=
  ec53842_1252_1_1347 ec53842_1252_1_183

@[reducible] noncomputable def ec53842_1252_1_1855 :
    Nat :=
  ec53842_1252_1_922 ec53842_1252_1_498

@[reducible] noncomputable def ec53842_1252_1_1865 :
    Nat :=
  ec53842_1252_1_986 ec53842_1252_1_415

@[reducible] noncomputable def ec53842_1252_1_1867 :
    Nat :=
  ec53842_1252_1_882 ec53842_1252_1_476

@[reducible] noncomputable def ec53842_1252_1_1884 :
    Nat :=
  ec53842_1252_1_932 ec53842_1252_1_542

@[reducible] noncomputable def ec53842_1252_1_1885 :
    Nat :=
  ec53842_1252_1_946 ec53842_1252_1_479

@[reducible] noncomputable def ec53842_1252_1_1886 :
    Nat :=
  Nat.mul (nat_lit 65536) ec53842_1252_1_1576

@[reducible] noncomputable def ec53842_1252_1_1890 :
    Nat :=
  ec53842_1252_1_1312 ec53842_1252_1_163

@[reducible] noncomputable def ec53842_1252_1_1897 :
    Nat :=
  ec53842_1252_1_915 ec53842_1252_1_348

@[reducible] noncomputable def ec53842_1252_1_1901 :
    Nat :=
  ec53842_1252_1_947 ec53842_1252_1_404

@[reducible] noncomputable def ec53842_1252_1_1902 :
    Nat :=
  ec53842_1252_1_892 ec53842_1252_1_515

@[reducible] noncomputable def ec53842_1252_1_1904 :
    Nat :=
  Nat.mul (nat_lit 2) ec53842_1252_1_1595

@[reducible] noncomputable def ec53842_1252_1_1906 :
    Nat :=
  ec53842_1252_1_891 ec53842_1252_1_498

@[reducible] noncomputable def ec53842_1252_1_1914 :
    Nat :=
  ec53842_1252_1_968 ec53842_1252_1_542

@[reducible] noncomputable def ec53842_1252_1_1918 :
    Nat :=
  ec53842_1252_1_883 ec53842_1252_1_437

@[reducible] noncomputable def ec53842_1252_1_1926 :
    Nat :=
  ec53842_1252_1_962 ec53842_1252_1_373

@[reducible] noncomputable def ec53842_1252_1_1928 :
    Nat :=
  Nat.mul (nat_lit 65536) ec53842_1252_1_1784

@[reducible] noncomputable def ec53842_1252_1_1966 :
    Nat :=
  ec53842_1252_1_974 ec53842_1252_1_373

@[reducible] noncomputable def ec53842_1252_1_1969 :
    Nat :=
  ec53842_1252_1_1334 ec53842_1252_1_313

@[reducible] noncomputable def ec53842_1252_1_1973 :
    Nat :=
  ec53842_1252_1_1350 ec53842_1252_1_313

@[reducible] noncomputable def ec53842_1252_1_1975 :
    Nat :=
  ec53842_1252_1_1316 ec53842_1252_1_163

@[reducible] noncomputable def ec53842_1252_1_1976 :
    Nat :=
  ec53842_1252_1_909 ec53842_1252_1_443

@[reducible] noncomputable def ec53842_1252_1_1977 :
    Nat :=
  ec53842_1252_1_878 ec53842_1252_1_472

@[reducible] noncomputable def ec53842_1252_1_1993 :
    Nat :=
  Nat.mul (nat_lit 1208925819614629173657600) ec53842_1252_1_1403

@[reducible] noncomputable def ec53842_1252_1_1995 :
    Nat :=
  ec53842_1252_1_1351 ec53842_1252_1_183

@[reducible] noncomputable def ec53842_1252_1_2003 :
    Nat :=
  ec53842_1252_1_1318 ec53842_1252_1_257

@[reducible] noncomputable def ec53842_1252_1_2008 :
    Nat :=
  Nat.mul (nat_lit 1208925819614629173657600) ec53842_1252_1_1765

@[reducible] noncomputable def ec53842_1252_1_2011 :
    Nat :=
  ec53842_1252_1_950 ec53842_1252_1_348

@[reducible] noncomputable def ec53842_1252_1_2034 :
    Nat :=
  Nat.mul (nat_lit 25) ec53842_1252_1_1581

@[reducible] noncomputable def ec53842_1252_1_2042 :
    Nat :=
  ec53842_1252_1_948 ec53842_1252_1_390

@[reducible] noncomputable def ec53842_1252_1_2045 :
    Nat :=
  ec53842_1252_1_977 ec53842_1252_1_515

@[reducible] noncomputable def ec53842_1252_1_2048 :
    Nat :=
  ec53842_1252_1_975 ec53842_1252_1_415

@[reducible] noncomputable def ec53842_1252_1_2050 :
    Nat :=
  ec53842_1252_1_971 ec53842_1252_1_476

@[reducible] noncomputable def ec53842_1252_1_2061 :
    Nat :=
  ec53842_1252_1_862 ec53842_1252_1_390

@[reducible] noncomputable def ec53842_1252_1_2066 :
    Nat :=
  ec53842_1252_1_868 ec53842_1252_1_479

@[reducible] noncomputable def ec53842_1252_1_2076 :
    Nat :=
  ec53842_1252_1_911 ec53842_1252_1_552

@[reducible] noncomputable def ec53842_1252_1_2079 :
    Nat :=
  ec53842_1252_1_961 ec53842_1252_1_437

@[reducible] noncomputable def ec53842_1252_1_2091 :
    Nat :=
  Nat.mul (nat_lit 7) ec53842_1252_1_1460

@[reducible] noncomputable def ec53842_1252_1_2111 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 16492673368062)) ec53842_1252_1_1586

@[reducible] noncomputable def ec53842_1252_1_2123 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 2951456533795322685554686)) ec53842_1252_1_1510

@[reducible] noncomputable def ec53842_1252_1_2127 :
    Nat :=
  Nat.mul (nat_lit 65536) ec53842_1252_1_1926

@[reducible] noncomputable def ec53842_1252_1_2974 :
    Nat :=
  ec53842_1252_1_2739 ec53842_1252_1_157

@[reducible] noncomputable def ec53842_1252_1_3031 :
    Nat :=
  ec53842_1252_1_2726 ec53842_1252_1_157

@[reducible] noncomputable def ec53842_1252_1_3055 :
    Nat :=
  Nat.mul (nat_lit 10000) ec53842_1252_1_2782

@[reducible] noncomputable def ec53842_1252_1_3064 :
    Nat :=
  Nat.add (nat_lit 0) ec53842_1252_1_2859

@[reducible] noncomputable def ec53842_1252_1_3166 :
    Nat :=
  ec53842_1252_1_3121 (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_3176 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec53842_1252_1_2983

@[reducible] noncomputable def ec53842_1252_1_3179 :
    Nat :=
  ec53842_1252_1_2726 ec53842_1252_1_370

@[reducible] noncomputable def ec53842_1252_1_3184 :
    Nat :=
  ec53842_1252_1_2735 ec53842_1252_1_394

@[reducible] noncomputable def ec53842_1252_1_3227 :
    Nat :=
  ec53842_1252_1_3123 (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_3228 :
    Nat :=
  ec53842_1252_1_3114 (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_3233 :
    Nat :=
  ec53842_1252_1_2739 ec53842_1252_1_370

@[reducible] noncomputable def ec53842_1252_1_3363 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 1208925819614629173657599991)) ec53842_1252_1_3064

@[reducible] noncomputable def ec53842_1252_1_3390 :
    Nat :=
  Nat.mul (nat_lit 70) ec53842_1252_1_3166

@[reducible] noncomputable def ec53842_1252_1_3392 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec53842_1252_1_3166

@[reducible] noncomputable def ec53842_1252_1_3401 :
    Nat :=
  ec53842_1252_1_3123 ec53842_1252_1_140

@[reducible] noncomputable def ec53842_1252_1_3411 :
    Nat :=
  ec53842_1252_1_2739 ec53842_1252_1_738

@[reducible] noncomputable def ec53842_1252_1_3413 :
    Nat :=
  ec53842_1252_1_3105 ec53842_1252_1_181

@[reducible] noncomputable def ec53842_1252_1_3427 :
    Nat :=
  Nat.mul (nat_lit 70) ec53842_1252_1_3328

@[reducible] noncomputable def ec53842_1252_1_3433 :
    Nat :=
  ec53842_1252_1_2726 ec53842_1252_1_738

@[reducible] noncomputable def ec53842_1252_1_3461 :
    Nat :=
  Nat.mul (nat_lit 18446744073709551616) ec53842_1252_1_3227

@[reducible] noncomputable def ec53842_1252_1_3472 :
    Nat :=
  Nat.add (nat_lit 0) ec53842_1252_1_3165

@[reducible] noncomputable def ec53842_1252_1_3484 :
    Nat :=
  Nat.add (nat_lit 0) ec53842_1252_1_3166

@[reducible] noncomputable def ec53842_1252_1_3497 :
    Nat :=
  Nat.add (nat_lit 0) ec53842_1252_1_3328

@[reducible] noncomputable def ec53842_1252_1_3514 :
    Nat :=
  Nat.add (nat_lit 0) ec53842_1252_1_3190

@[reducible] noncomputable def ec53842_1252_1_3517 :
    Nat :=
  Nat.mul (nat_lit 18446744073709551616) ec53842_1252_1_3228

@[reducible] noncomputable def ec53842_1252_1_3545 :
    Nat :=
  ec53842_1252_1_3369 (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_3677 :
    Nat :=
  Nat.mul (nat_lit 18446744073709551616) ec53842_1252_1_3384

@[reducible] noncomputable def ec53842_1252_1_3684 :
    Nat :=
  ec53842_1252_1_2726 ec53842_1252_1_1250

@[reducible] noncomputable def ec53842_1252_1_3694 :
    Nat :=
  ec53842_1252_1_2739 ec53842_1252_1_1250

@[reducible] noncomputable def ec53842_1252_1_3697 :
    Nat :=
  ec53842_1252_1_3150 ec53842_1252_1_534

@[reducible] noncomputable def ec53842_1252_1_3723 :
    Nat :=
  ec53842_1252_1_3122 ec53842_1252_1_359

@[reducible] noncomputable def ec53842_1252_1_3734 :
    Nat :=
  ec53842_1252_1_3123 ec53842_1252_1_359

@[reducible] noncomputable def ec53842_1252_1_3742 :
    Nat :=
  ec53842_1252_1_3114 ec53842_1252_1_534

@[reducible] noncomputable def ec53842_1252_1_3746 :
    Nat :=
  ec53842_1252_1_2742 ec53842_1252_1_1192

@[reducible] noncomputable def ec53842_1252_1_3751 :
    Nat :=
  ec53842_1252_1_2735 ec53842_1252_1_1192

@[reducible] noncomputable def ec53842_1252_1_3772 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 3565261268512797115471178301439)) ec53842_1252_1_3484

@[reducible] noncomputable def ec53842_1252_1_3785 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 6649092007880460455116799929)) ec53842_1252_1_3497

@[reducible] noncomputable def ec53842_1252_1_3791 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 1208925819614629173657599929)) ec53842_1252_1_3514

@[reducible] noncomputable def ec53842_1252_1_3793 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 83076749735348316164814206227447807)) ec53842_1252_1_3472

@[reducible] noncomputable def ec53842_1252_1_3814 :
    Nat :=
  Nat.add (nat_lit 0) ec53842_1252_1_3723

@[reducible] noncomputable def ec53842_1252_1_3816 :
    Nat :=
  ec53842_1252_1_2739 ec53842_1252_1_1361

@[reducible] noncomputable def ec53842_1252_1_3817 :
    Nat :=
  Nat.mul (nat_lit 8) ec53842_1252_1_3684

@[reducible] noncomputable def ec53842_1252_1_3819 :
    Nat :=
  Nat.mul (nat_lit 70) ec53842_1252_1_3759

@[reducible] noncomputable def ec53842_1252_1_3830 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec53842_1252_1_3700

@[reducible] noncomputable def ec53842_1252_1_3832 :
    Nat :=
  ec53842_1252_1_3122 ec53842_1252_1_719

@[reducible] noncomputable def ec53842_1252_1_3843 :
    Nat :=
  Nat.add (nat_lit 0) ec53842_1252_1_3700

@[reducible] noncomputable def ec53842_1252_1_3844 :
    Nat :=
  ec53842_1252_1_3379 ec53842_1252_1_365

@[reducible] noncomputable def ec53842_1252_1_3849 :
    Nat :=
  ec53842_1252_1_3792 (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_3862 :
    Nat :=
  ec53842_1252_1_3105 ec53842_1252_1_821

@[reducible] noncomputable def ec53842_1252_1_3873 :
    Nat :=
  Nat.add (nat_lit 0) ec53842_1252_1_3685

@[reducible] noncomputable def ec53842_1252_1_3875 :
    Nat :=
  ec53842_1252_1_3150 ec53842_1252_1_775

@[reducible] noncomputable def ec53842_1252_1_3897 :
    Nat :=
  Nat.add (nat_lit 0) ec53842_1252_1_3697

@[reducible] noncomputable def ec53842_1252_1_3906 :
    Nat :=
  ec53842_1252_1_3561 ec53842_1252_1_63

@[reducible] noncomputable def ec53842_1252_1_3908 :
    Nat :=
  ec53842_1252_1_3783 (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_3935 :
    Nat :=
  Nat.add (nat_lit 0) ec53842_1252_1_3759

@[reducible] noncomputable def ec53842_1252_1_3961 :
    Nat :=
  ec53842_1252_1_3114 ec53842_1252_1_775

@[reducible] noncomputable def ec53842_1252_1_4025 :
    Nat :=
  ec53842_1252_1_3554 ec53842_1252_1_432

@[reducible] noncomputable def ec53842_1252_1_4029 :
    Nat :=
  Nat.mul (nat_lit 18446744073709551616) ec53842_1252_1_3849

@[reducible] noncomputable def ec53842_1252_1_4046 :
    Nat :=
  Nat.mul (nat_lit 1) ec53842_1252_1_3832

@[reducible] noncomputable def ec53842_1252_1_4056 :
    Nat :=
  Nat.mul (nat_lit 100) ec53842_1252_1_3862

@[reducible] noncomputable def ec53842_1252_1_4060 :
    Nat :=
  Nat.mul (nat_lit 1) ec53842_1252_1_3875

@[reducible] noncomputable def ec53842_1252_1_4070 :
    Nat :=
  Nat.add (nat_lit 0) ec53842_1252_1_3906

@[reducible] noncomputable def ec53842_1252_1_4073 :
    Nat :=
  ec53842_1252_1_3114 ec53842_1252_1_1133

@[reducible] noncomputable def ec53842_1252_1_4089 :
    Nat :=
  ec53842_1252_1_3561 ec53842_1252_1_432

@[reducible] noncomputable def ec53842_1252_1_4102 :
    Nat :=
  Nat.mul (nat_lit 11000) ec53842_1252_1_3816

@[reducible] noncomputable def ec53842_1252_1_4103 :
    Nat :=
  Nat.mul (nat_lit 100) ec53842_1252_1_3961

@[reducible] noncomputable def ec53842_1252_1_4115 :
    Nat :=
  Nat.mul (nat_lit 10000) ec53842_1252_1_3839

@[reducible] noncomputable def ec53842_1252_1_4118 :
    Nat :=
  ec53842_1252_1_2726 ec53842_1252_1_1912

@[reducible] noncomputable def ec53842_1252_1_4119 :
    Nat :=
  Nat.mul (nat_lit 18446744073709551616) ec53842_1252_1_3908

@[reducible] noncomputable def ec53842_1252_1_4132 :
    Nat :=
  ec53842_1252_1_2739 ec53842_1252_1_1912

@[reducible] noncomputable def ec53842_1252_1_4148 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 120892581961462917365759999369)) ec53842_1252_1_3935

@[reducible] noncomputable def ec53842_1252_1_4155 :
    Nat :=
  ec53842_1252_1_1 ec53842_1252_1_3814

@[reducible] noncomputable def ec53842_1252_1_4163 :
    Nat :=
  ec53842_1252_1_1 ec53842_1252_1_3897

@[reducible] noncomputable def ec53842_1252_1_4166 :
    Nat :=
  ec53842_1252_1_281 ec53842_1252_1_3843

@[reducible] noncomputable def ec53842_1252_1_4171 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 5444517870735014201765735562715924004863)) ec53842_1252_1_3873

@[reducible] noncomputable def ec53842_1252_1_4180 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec53842_1252_1_4040

@[reducible] noncomputable def ec53842_1252_1_4211 :
    Nat :=
  ec53842_1252_1_3150 ec53842_1252_1_1743

@[reducible] noncomputable def ec53842_1252_1_4228 :
    Nat :=
  ec53842_1252_1_3783 ec53842_1252_1_450

@[reducible] noncomputable def ec53842_1252_1_4257 :
    Nat :=
  ec53842_1252_1_3561 ec53842_1252_1_790

@[reducible] noncomputable def ec53842_1252_1_4259 :
    Nat :=
  ec53842_1252_1_3379 ec53842_1252_1_1161

@[reducible] noncomputable def ec53842_1252_1_4300 :
    Nat :=
  ec53842_1252_1_3554 ec53842_1252_1_790

@[reducible] noncomputable def ec53842_1252_1_4314 :
    Nat :=
  ec53842_1252_1_3589 ec53842_1252_1_837

@[reducible] noncomputable def ec53842_1252_1_4317 :
    Nat :=
  Nat.mul (nat_lit 100) ec53842_1252_1_4039

@[reducible] noncomputable def ec53842_1252_1_4335 :
    Nat :=
  ec53842_1252_1_42 ec53842_1252_1_4070

@[reducible] noncomputable def ec53842_1252_1_4351 :
    Nat :=
  ec53842_1252_1_3800 ec53842_1252_1_693

@[reducible] noncomputable def ec53842_1252_1_4381 :
    Nat :=
  ec53842_1252_1_3554 ec53842_1252_1_1163

@[reducible] noncomputable def ec53842_1252_1_4394 :
    Nat :=
  ec53842_1252_1_3783 ec53842_1252_1_693

@[reducible] noncomputable def ec53842_1252_1_4410 :
    Nat :=
  ec53842_1252_1_3792 ec53842_1252_1_659

@[reducible] noncomputable def ec53842_1252_1_4431 :
    Nat :=
  ec53842_1252_1_3596 ec53842_1252_1_1242

@[reducible] noncomputable def ec53842_1252_1_4439 :
    Nat :=
  ec53842_1252_1_3122 ec53842_1252_1_2085

@[reducible] noncomputable def ec53842_1252_1_4465 :
    Nat :=
  ec53842_1252_1_3369 ec53842_1252_1_1717

@[reducible] noncomputable def ec53842_1252_1_4467 :
    Nat :=
  ec53842_1252_1_3561 ec53842_1252_1_1163

@[reducible] noncomputable def ec53842_1252_1_4479 :
    Nat :=
  ec53842_1252_1_3123 ec53842_1252_1_2085

@[reducible] noncomputable def ec53842_1252_1_4487 :
    Nat :=
  Nat.add (nat_lit 0) ec53842_1252_1_4174

@[reducible] noncomputable def ec53842_1252_1_4524 :
    Nat :=
  ec53842_1252_1_3369 ec53842_1252_1_2067

@[reducible] noncomputable def ec53842_1252_1_4525 :
    Nat :=
  ec53842_1252_1_3798 ec53842_1252_1_1056

@[reducible] noncomputable def ec53842_1252_1_4531 :
    Nat :=
  ec53842_1252_1_3561 ec53842_1252_1_1738

@[reducible] noncomputable def ec53842_1252_1_4545 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec53842_1252_1_4381

@[reducible] noncomputable def ec53842_1252_1_4572 :
    Nat :=
  ec53842_1252_1_3792 ec53842_1252_1_1056

@[reducible] noncomputable def ec53842_1252_1_4580 :
    Nat :=
  ec53842_1252_1_3970 ec53842_1252_1_692

@[reducible] noncomputable def ec53842_1252_1_4583 :
    Nat :=
  ec53842_1252_1_3122 ec53842_1252_1_2338

@[reducible] noncomputable def ec53842_1252_1_4585 :
    Nat :=
  ec53842_1252_1_3981 ec53842_1252_1_692

@[reducible] noncomputable def ec53842_1252_1_4629 :
    Nat :=
  ec53842_1252_1_3105 ec53842_1252_1_2200

@[reducible] noncomputable def ec53842_1252_1_4644 :
    Nat :=
  ec53842_1252_1_3114 ec53842_1252_1_2238

@[reducible] noncomputable def ec53842_1252_1_4648 :
    Nat :=
  ec53842_1252_1_3554 ec53842_1252_1_1738

@[reducible] noncomputable def ec53842_1252_1_4676 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 95073793808191385415160184176639)) ec53842_1252_1_4487

@[reducible] noncomputable def ec53842_1252_1_4681 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3912) ec53842_1252_1_658 ec53842_1252_1_3818

@[reducible] noncomputable def ec53842_1252_1_4687 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 317544) ec53842_1252_1_664 ec53842_1252_1_3912

@[reducible] noncomputable def ec53842_1252_1_4722 :
    Nat :=
  Nat.mul (nat_lit 100) ec53842_1252_1_4524

@[reducible] noncomputable def ec53842_1252_1_4744 :
    Nat :=
  ec53842_1252_1_3783 ec53842_1252_1_1422

@[reducible] noncomputable def ec53842_1252_1_4751 :
    Nat :=
  ec53842_1252_1_3981 ec53842_1252_1_1024

@[reducible] noncomputable def ec53842_1252_1_4770 :
    Nat :=
  ec53842_1252_1_3150 ec53842_1252_1_2403

@[reducible] noncomputable def ec53842_1252_1_4788 :
    Nat :=
  Nat.mul (nat_lit 70) ec53842_1252_1_4567

@[reducible] noncomputable def ec53842_1252_1_4792 :
    Nat :=
  ec53842_1252_1_4162 ec53842_1252_1_804

@[reducible] noncomputable def ec53842_1252_1_4806 :
    Nat :=
  Nat.add (nat_lit 0) ec53842_1252_1_4567

@[reducible] noncomputable def ec53842_1252_1_4817 :
    Nat :=
  ec53842_1252_1_3121 ec53842_1252_1_2440

@[reducible] noncomputable def ec53842_1252_1_4831 :
    Nat :=
  ec53842_1252_1_3800 ec53842_1252_1_1422

@[reducible] noncomputable def ec53842_1252_1_4839 :
    Nat :=
  ec53842_1252_1_3792 ec53842_1252_1_1691

@[reducible] noncomputable def ec53842_1252_1_4842 :
    Nat :=
  Nat.mul (nat_lit 65536) ec53842_1252_1_4629

@[reducible] noncomputable def ec53842_1252_1_4847 :
    Nat :=
  ec53842_1252_1_3596 ec53842_1252_1_2077

@[reducible] noncomputable def ec53842_1252_1_4852 :
    Nat :=
  ec53842_1252_1_3798 ec53842_1252_1_1691

@[reducible] noncomputable def ec53842_1252_1_4857 :
    Nat :=
  Nat.mul (nat_lit 3) ec53842_1252_1_4573

@[reducible] noncomputable def ec53842_1252_1_4862 :
    (ι : Type) → Fintype ι → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (ι : Type) (ec_h0 : Fintype ι) ↦ ec53842_1252_1_646 (ec53842_1252_1_4205 ι ec_h0)

@[reducible] noncomputable def ec53842_1252_1_4884 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  ec53842_1252_1_771 ec53842_1252_1_4322

@[reducible] noncomputable def ec53842_1252_1_4888 :
    Nat :=
  ec53842_1252_1_3105 ec53842_1252_1_2651

@[reducible] noncomputable def ec53842_1252_1_4894 :
    Nat :=
  ec53842_1252_1_3150 ec53842_1252_1_2641

@[reducible] noncomputable def ec53842_1252_1_4902 :
    Nat :=
  ec53842_1252_1_3800 ec53842_1252_1_2054

@[reducible] noncomputable def ec53842_1252_1_4904 :
    Nat :=
  ec53842_1252_1_4162 ec53842_1252_1_1301

@[reducible] noncomputable def ec53842_1252_1_4921 :
    Nat :=
  ec53842_1252_1_3589 ec53842_1252_1_2282

@[reducible] noncomputable def ec53842_1252_1_4925 :
    Nat :=
  ec53842_1252_1_3792 ec53842_1252_1_2001

@[reducible] noncomputable def ec53842_1252_1_4929 :
    Nat :=
  ec53842_1252_1_3122 ec53842_1252_1_2630

@[reducible] noncomputable def ec53842_1252_1_4937 :
    Nat :=
  ec53842_1252_1_3798 ec53842_1252_1_2001

@[reducible] noncomputable def ec53842_1252_1_4968 :
    Nat :=
  ec53842_1252_1_3369 ec53842_1252_1_2539

@[reducible] noncomputable def ec53842_1252_1_4985 :
    Nat :=
  Nat.add (nat_lit 0) ec53842_1252_1_4851

@[reducible] noncomputable def ec53842_1252_1_4987 :
    Nat :=
  Nat.add (nat_lit 0) ec53842_1252_1_4713

@[reducible] noncomputable def ec53842_1252_1_5014 :
    Nat :=
  ec53842_1252_1_3783 ec53842_1252_1_2054

@[reducible] noncomputable def ec53842_1252_1_5015 :
    Nat :=
  ec53842_1252_1_4160 ec53842_1252_1_1301

@[reducible] noncomputable def ec53842_1252_1_5031 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 218076468058462760209129661381474014986214)) ec53842_1252_1_4806

@[reducible] noncomputable def ec53842_1252_1_5033 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1352) ec53842_1252_1_431 ec53842_1252_1_4346

@[reducible] noncomputable def ec53842_1252_1_5034 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 676) ec53842_1252_1_382 ec53842_1252_1_4484

@[reducible] noncomputable def ec53842_1252_1_5049 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec53842_1252_1_502 ec53842_1252_1_4340

@[reducible] noncomputable def ec53842_1252_1_5075 :
    Nat :=
  Nat.mul (nat_lit 2) ec53842_1252_1_4921

@[reducible] noncomputable def ec53842_1252_1_5083 :
    Nat :=
  ec53842_1252_1_3596 ec53842_1252_1_2489

@[reducible] noncomputable def ec53842_1252_1_5106 :
    Nat :=
  Nat.mul (nat_lit 65536) ec53842_1252_1_4888

@[reducible] noncomputable def ec53842_1252_1_5121 :
    Nat :=
  Nat.mul (nat_lit 65536) ec53842_1252_1_5012

@[reducible] noncomputable def ec53842_1252_1_5136 :
    Nat :=
  ec53842_1252_1_3554 ec53842_1252_1_2437

@[reducible] noncomputable def ec53842_1252_1_5154 :
    Nat :=
  ec53842_1252_1_4162 ec53842_1252_1_1778

@[reducible] noncomputable def ec53842_1252_1_5175 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 2720897805899823951493048297345959775436799)) ec53842_1252_1_4987

@[reducible] noncomputable def ec53842_1252_1_5197 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 163334174992582778566896051760486021778636799)) ec53842_1252_1_4985

@[reducible] noncomputable def ec53842_1252_1_5260 :
    Nat :=
  ec53842_1252_1_3800 ec53842_1252_1_2399

@[reducible] noncomputable def ec53842_1252_1_5296 :
    Nat :=
  ec53842_1252_1_3589 ec53842_1252_1_2661

@[reducible] noncomputable def ec53842_1252_1_5311 :
    Nat :=
  ec53842_1252_1_3798 ec53842_1252_1_2481

@[reducible] noncomputable def ec53842_1252_1_5316 :
    Nat :=
  ec53842_1252_1_3561 ec53842_1252_1_2607

@[reducible] noncomputable def ec53842_1252_1_5365 :
    Nat :=
  Nat.mul (nat_lit 70) ec53842_1252_1_5290

@[reducible] noncomputable def ec53842_1252_1_5367 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec53842_1252_1_5290

@[reducible] noncomputable def ec53842_1252_1_5384 :
    Nat :=
  ec53842_1252_1_4160 ec53842_1252_1_2225

@[reducible] noncomputable def ec53842_1252_1_5391 :
    Nat :=
  ec53842_1252_1_3554 ec53842_1252_1_2847

@[reducible] noncomputable def ec53842_1252_1_5417 :
    Nat :=
  ec53842_1252_1_3589 ec53842_1252_1_2871

@[reducible] noncomputable def ec53842_1252_1_5451 :
    Nat :=
  Nat.add (nat_lit 0) ec53842_1252_1_5209

@[reducible] noncomputable def ec53842_1252_1_5463 :
    Nat :=
  Nat.mul (nat_lit 70) ec53842_1252_1_5209

@[reducible] noncomputable def ec53842_1252_1_5498 :
    Nat :=
  ec53842_1252_1_4160 ec53842_1252_1_2493

@[reducible] noncomputable def ec53842_1252_1_5502 :
    Nat :=
  ec53842_1252_1_5172 ec53842_1252_1_526

@[reducible] noncomputable def ec53842_1252_1_5530 :
    Nat :=
  ec53842_1252_1_3792 ec53842_1252_1_2903

@[reducible] noncomputable def ec53842_1252_1_5532 :
    Nat :=
  ec53842_1252_1_3981 ec53842_1252_1_2608

@[reducible] noncomputable def ec53842_1252_1_5534 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  ec53842_1252_1_1265 ec53842_1252_1_4880

@[reducible] noncomputable def ec53842_1252_1_5542 :
    Nat :=
  Nat.add ec53842_1252_1_3694 ec53842_1252_1_2859

@[reducible] noncomputable def ec53842_1252_1_5567 :
    Nat :=
  ec53842_1252_1_3783 ec53842_1252_1_2828

@[reducible] noncomputable def ec53842_1252_1_5592 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 54445178707350154106454163632121483100159)) ec53842_1252_1_5451

@[reducible] noncomputable def ec53842_1252_1_5658 :
    Nat :=
  ec53842_1252_1_3970 ec53842_1252_1_2875

@[reducible] noncomputable def ec53842_1252_1_5672 :
    Nat :=
  Nat.add ec53842_1252_1_3751 ec53842_1252_1_3055

@[reducible] noncomputable def ec53842_1252_1_5679 :
    Nat :=
  Nat.add ec53842_1252_1_3233 ec53842_1252_1_3433

@[reducible] noncomputable def ec53842_1252_1_5684 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  ec53842_1252_1_773 ec53842_1252_1_5171

@[reducible] noncomputable def ec53842_1252_1_5702 :
    Nat :=
  ec53842_1252_1_5172 ec53842_1252_1_792

@[reducible] noncomputable def ec53842_1252_1_5714 :
    Nat :=
  Nat.mul (nat_lit 100) ec53842_1252_1_5502

@[reducible] noncomputable def ec53842_1252_1_5722 :
    (ι : Type) → Fintype ι → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C : Nat) ↦ ec53842_1252_1_1195 (ec53842_1252_1_5048 ι ec_h0 C)

@[reducible] noncomputable def ec53842_1252_1_5747 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 7)) ec53842_1252_1_5542

@[reducible] noncomputable def ec53842_1252_1_5809 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3236) ec53842_1252_1_1114 ec53842_1252_1_5046

@[reducible] noncomputable def ec53842_1252_1_5814 :
    Nat :=
  Nat.add ec53842_1252_1_3184 ec53842_1252_1_3746

@[reducible] noncomputable def ec53842_1252_1_5853 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 26296400) ec53842_1252_1_1164 ec53842_1252_1_5025

@[reducible] noncomputable def ec53842_1252_1_5861 :
    Nat :=
  ec53842_1252_1_3970 ec53842_1252_1_2942

@[reducible] noncomputable def ec53842_1252_1_5863 :
    Nat :=
  ec53842_1252_1_5186 ec53842_1252_1_1135

@[reducible] noncomputable def ec53842_1252_1_5900 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5776) ec53842_1252_1_636 ec53842_1252_1_5321

@[reducible] noncomputable def ec53842_1252_1_5944 :
    Nat :=
  Nat.add ec53842_1252_1_2974 ec53842_1252_1_4115

@[reducible] noncomputable def ec53842_1252_1_5951 :
    Nat :=
  ec53842_1252_1_3760 ec53842_1252_1_3392

@[reducible] noncomputable def ec53842_1252_1_5969 :
    Nat :=
  Nat.mul (nat_lit 65536) ec53842_1252_1_5861

@[reducible] noncomputable def ec53842_1252_1_5973 :
    Nat :=
  Nat.add ec53842_1252_1_4132 ec53842_1252_1_3031

@[reducible] noncomputable def ec53842_1252_1_5976 :
    Nat :=
  ec53842_1252_1_5172 ec53842_1252_1_1431

@[reducible] noncomputable def ec53842_1252_1_5983 :
    Nat :=
  ec53842_1252_1_3800 ec53842_1252_1_3447

@[reducible] noncomputable def ec53842_1252_1_5988 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1076) ec53842_1252_1_672 ec53842_1252_1_5328

@[reducible] noncomputable def ec53842_1252_1_5994 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 503944) ec53842_1252_1_733 ec53842_1252_1_5320

@[reducible] noncomputable def ec53842_1252_1_5998 :
    Nat :=
  ec53842_1252_1_3798 ec53842_1252_1_3553

@[reducible] noncomputable def ec53842_1252_1_6096 :
    Nat :=
  ec53842_1252_1_5172 ec53842_1252_1_1874

@[reducible] noncomputable def ec53842_1252_1_6109 :
    Nat :=
  Nat.add ec53842_1252_1_4102 ec53842_1252_1_3179

@[reducible] noncomputable def ec53842_1252_1_6121 :
    Nat :=
  ec53842_1252_1_4162 ec53842_1252_1_3222

@[reducible] noncomputable def ec53842_1252_1_6140 :
    Nat :=
  Nat.mul (nat_lit 65536) ec53842_1252_1_5976

@[reducible] noncomputable def ec53842_1252_1_6155 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (c : Nat) ↦ ec53842_1252_1_773 (ec53842_1252_1_5683 c)

@[reducible] noncomputable def ec53842_1252_1_6165 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (S : Nat) ↦ ec53842_1252_1_773 (ec53842_1252_1_5652 S)

@[reducible] noncomputable def ec53842_1252_1_6168 :
    Nat :=
  Nat.add ec53842_1252_1_4056 ec53842_1252_1_3390

@[reducible] noncomputable def ec53842_1252_1_6175 :
    Nat :=
  ec53842_1252_1_5172 ec53842_1252_1_2139

@[reducible] noncomputable def ec53842_1252_1_6189 :
    Nat :=
  ec53842_1252_1_5186 ec53842_1252_1_2139

@[reducible] noncomputable def ec53842_1252_1_6224 :
    Nat :=
  Nat.add (nat_lit 0) ec53842_1252_1_6047

@[reducible] noncomputable def ec53842_1252_1_6250 :
    Nat :=
  Nat.add ec53842_1252_1_4103 ec53842_1252_1_3427

@[reducible] noncomputable def ec53842_1252_1_6267 :
    Nat :=
  Nat.add ec53842_1252_1_4311 ec53842_1252_1_3176

@[reducible] noncomputable def ec53842_1252_1_6284 :
    (ι : Type) → Fintype ι → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (ι : Type) (ec_h0 : Fintype ι) ↦ ec53842_1252_1_773 (ec53842_1252_1_5784 ι ec_h0)

@[reducible] noncomputable def ec53842_1252_1_6286 :
    (ι : Type) → Fintype ι → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (ι : Type) (ec_h0 : Fintype ι) ↦ ec53842_1252_1_773 (ec53842_1252_1_5788 ι ec_h0)

@[reducible] noncomputable def ec53842_1252_1_6301 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (c : Nat) ↦ ec53842_1252_1_773 (ec53842_1252_1_5785 c)

@[reducible] noncomputable def ec53842_1252_1_6319 :
    Nat :=
  ec53842_1252_1_5186 ec53842_1252_1_2417

@[reducible] noncomputable def ec53842_1252_1_6339 :
    Nat :=
  Nat.add ec53842_1252_1_4317 ec53842_1252_1_3544

@[reducible] noncomputable def ec53842_1252_1_6370 :
    Nat :=
  Nat.mul (nat_lit 65536) ec53842_1252_1_6175

@[reducible] noncomputable def ec53842_1252_1_6373 :
    Nat :=
  ec53842_1252_1_4160 ec53842_1252_1_3699

@[reducible] noncomputable def ec53842_1252_1_6388 :
    Nat :=
  ec53842_1252_1_5172 ec53842_1252_1_2417

@[reducible] noncomputable def ec53842_1252_1_6412 :
    Nat :=
  ec53842_1252_1_24 ec53842_1252_1_6168

@[reducible] noncomputable def ec53842_1252_1_6416 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  ec53842_1252_1_773 ec53842_1252_1_5910

@[reducible] noncomputable def ec53842_1252_1_6419 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 417779199)) ec53842_1252_1_6224

@[reducible] noncomputable def ec53842_1252_1_6438 :
    Nat :=
  Nat.add ec53842_1252_1_4300 ec53842_1252_1_3750

@[reducible] noncomputable def ec53842_1252_1_6449 :
    Nat :=
  ec53842_1252_1_5186 ec53842_1252_1_2671

@[reducible] noncomputable def ec53842_1252_1_6482 :
    Nat :=
  Nat.add ec53842_1252_1_4118 ec53842_1252_1_3817

@[reducible] noncomputable def ec53842_1252_1_6486 :
    Nat :=
  Nat.add ec53842_1252_1_3785 ec53842_1252_1_4163

@[reducible] noncomputable def ec53842_1252_1_6490 :
    Nat :=
  ec53842_1252_1_4162 ec53842_1252_1_3931

@[reducible] noncomputable def ec53842_1252_1_6511 :
    Nat :=
  Nat.add ec53842_1252_1_3791 ec53842_1252_1_4155

@[reducible] noncomputable def ec53842_1252_1_6517 :
    Nat :=
  Nat.add ec53842_1252_1_4479 ec53842_1252_1_3401

@[reducible] noncomputable def ec53842_1252_1_6518 :
    Nat :=
  Nat.add ec53842_1252_1_4603 ec53842_1252_1_3218

@[reducible] noncomputable def ec53842_1252_1_6535 :
    Nat :=
  ec53842_1252_1_236 ec53842_1252_1_6339

@[reducible] noncomputable def ec53842_1252_1_6558 :
    Nat :=
  Nat.add ec53842_1252_1_4264 ec53842_1252_1_3914

@[reducible] noncomputable def ec53842_1252_1_6568 :
    Nat :=
  Nat.add ec53842_1252_1_4064 ec53842_1252_1_4022

@[reducible] noncomputable def ec53842_1252_1_6582 :
    Nat :=
  Nat.mul (nat_lit 65536) ec53842_1252_1_6462

@[reducible] noncomputable def ec53842_1252_1_6588 :
    Nat :=
  ec53842_1252_1_5186 ec53842_1252_1_2818

@[reducible] noncomputable def ec53842_1252_1_6604 :
    Nat :=
  ec53842_1252_1_5172 ec53842_1252_1_2818

@[reducible] noncomputable def ec53842_1252_1_6632 :
    Nat :=
  Nat.add ec53842_1252_1_4587 ec53842_1252_1_3549

@[reducible] noncomputable def ec53842_1252_1_6658 :
    Nat :=
  Nat.add ec53842_1252_1_4211 ec53842_1252_1_4060

@[reducible] noncomputable def ec53842_1252_1_6693 :
    Nat :=
  Nat.add ec53842_1252_1_4817 ec53842_1252_1_3392

@[reducible] noncomputable def ec53842_1252_1_6718 :
    Nat :=
  Nat.add ec53842_1252_1_4228 ec53842_1252_1_4043

@[reducible] noncomputable def ec53842_1252_1_6727 :
    Nat :=
  Nat.add ec53842_1252_1_4025 ec53842_1252_1_4257

@[reducible] noncomputable def ec53842_1252_1_6767 :
    Nat :=
  ec53842_1252_1_44 ec53842_1252_1_6558

@[reducible] noncomputable def ec53842_1252_1_6771 :
    Nat :=
  Nat.add ec53842_1252_1_4171 ec53842_1252_1_4335

@[reducible] noncomputable def ec53842_1252_1_6781 :
    Nat :=
  Nat.add ec53842_1252_1_3517 ec53842_1252_1_4894

@[reducible] noncomputable def ec53842_1252_1_6783 :
    Nat :=
  ec53842_1252_1_3592 ec53842_1252_1_4939

@[reducible] noncomputable def ec53842_1252_1_6784 :
    Nat :=
  Nat.add ec53842_1252_1_3461 ec53842_1252_1_4929

@[reducible] noncomputable def ec53842_1252_1_6788 :
    Nat :=
  Nat.add ec53842_1252_1_4968 ec53842_1252_1_3545

@[reducible] noncomputable def ec53842_1252_1_6821 :
    Nat :=
  ec53842_1252_1_5172 ec53842_1252_1_3208

@[reducible] noncomputable def ec53842_1252_1_6836 :
    Nat :=
  Nat.add ec53842_1252_1_4721 ec53842_1252_1_3730

@[reducible] noncomputable def ec53842_1252_1_6840 :
    Nat :=
  Nat.add ec53842_1252_1_4439 ec53842_1252_1_4046

@[reducible] noncomputable def ec53842_1252_1_6841 :
    Nat :=
  Nat.mul (nat_lit 30000) ec53842_1252_1_6726

@[reducible] noncomputable def ec53842_1252_1_6861 :
    Nat :=
  ec53842_1252_1_5186 ec53842_1252_1_3208

@[reducible] noncomputable def ec53842_1252_1_6872 :
    Nat :=
  ec53842_1252_1_80 ec53842_1252_1_6727

@[reducible] noncomputable def ec53842_1252_1_6882 :
    Nat :=
  ec53842_1252_1_238 ec53842_1252_1_6718

@[reducible] noncomputable def ec53842_1252_1_6886 :
    Nat :=
  Nat.add ec53842_1252_1_4465 ec53842_1252_1_4259

@[reducible] noncomputable def ec53842_1252_1_6897 :
    Nat :=
  Nat.add ec53842_1252_1_4314 ec53842_1252_1_4431

@[reducible] noncomputable def ec53842_1252_1_6899 :
    Nat :=
  Nat.add ec53842_1252_1_4849 ec53842_1252_1_3830

@[reducible] noncomputable def ec53842_1252_1_6928 :
    Nat :=
  ec53842_1252_1_4157 ec53842_1252_1_4519

@[reducible] noncomputable def ec53842_1252_1_6941 :
    Nat :=
  Nat.add ec53842_1252_1_4410 ec53842_1252_1_4269

@[reducible] noncomputable def ec53842_1252_1_6972 :
    Nat :=
  Nat.add ec53842_1252_1_4722 ec53842_1252_1_3819

@[reducible] noncomputable def ec53842_1252_1_6977 :
    Nat :=
  Nat.add ec53842_1252_1_3413 ec53842_1252_1_5150

@[reducible] noncomputable def ec53842_1252_1_6986 :
    Nat :=
  ec53842_1252_1_307 ec53842_1252_1_6783

@[reducible] noncomputable def ec53842_1252_1_6990 :
    Nat :=
  ec53842_1252_1_41 ec53842_1252_1_6784

@[reducible] noncomputable def ec53842_1252_1_6996 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 360447999)) ec53842_1252_1_6781

@[reducible] noncomputable def ec53842_1252_1_7006 :
    Nat :=
  Nat.add ec53842_1252_1_3677 ec53842_1252_1_5161

@[reducible] noncomputable def ec53842_1252_1_7038 :
    Nat :=
  ec53842_1252_1_5186 ec53842_1252_1_3701

@[reducible] noncomputable def ec53842_1252_1_7039 :
    Nat :=
  Nat.add ec53842_1252_1_4770 ec53842_1252_1_4060

@[reducible] noncomputable def ec53842_1252_1_7044 :
    Nat :=
  ec53842_1252_1_5172 ec53842_1252_1_3701

@[reducible] noncomputable def ec53842_1252_1_7049 :
    Nat :=
  ec53842_1252_1_4149 ec53842_1252_1_4721

@[reducible] noncomputable def ec53842_1252_1_7071 :
    (ι : Type) → Fintype ι → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C : Nat) ↦ ec53842_1252_1_773 (ec53842_1252_1_6652 ι ec_h0 C)

@[reducible] noncomputable def ec53842_1252_1_7078 :
    (ι : Type) → Fintype ι → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (ι : Type) (ec_h0 : Fintype ι) ↦ ec53842_1252_1_1265 (ec53842_1252_1_6536 ι ec_h0)

@[reducible] noncomputable def ec53842_1252_1_7104 :
    Nat :=
  ec53842_1252_1_54 ec53842_1252_1_6977

@[reducible] noncomputable def ec53842_1252_1_7109 :
    Nat :=
  ec53842_1252_1_104 ec53842_1252_1_6886

@[reducible] noncomputable def ec53842_1252_1_7114 :
    (ι : Type) → Fintype ι → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c : Nat) ↦ ec53842_1252_1_773 (ec53842_1252_1_6656 ι ec_h0 C c)

@[reducible] noncomputable def ec53842_1252_1_7122 :
    Nat :=
  ec53842_1252_1_248 ec53842_1252_1_6897

@[reducible] noncomputable def ec53842_1252_1_7129 :
    Nat :=
  ec53842_1252_1_236 ec53842_1252_1_6972

@[reducible] noncomputable def ec53842_1252_1_7137 :
    Nat :=
  ec53842_1252_1_5172 ec53842_1252_1_3892

@[reducible] noncomputable def ec53842_1252_1_7179 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 168363582464) ec53842_1252_1_753 ec53842_1252_1_6650

@[reducible] noncomputable def ec53842_1252_1_7205 :
    Nat :=
  ec53842_1252_1_5186 ec53842_1252_1_3892

@[reducible] noncomputable def ec53842_1252_1_7233 :
    Nat :=
  ec53842_1252_1_178 ec53842_1252_1_7006

@[reducible] noncomputable def ec53842_1252_1_7254 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  ec53842_1252_1_773 ec53842_1252_1_6876

@[reducible] noncomputable def ec53842_1252_1_7256 :
    Nat :=
  ec53842_1252_1_4510 ec53842_1252_1_4849

@[reducible] noncomputable def ec53842_1252_1_7271 :
    Nat :=
  ec53842_1252_1_4334 ec53842_1252_1_4922

@[reducible] noncomputable def ec53842_1252_1_7283 :
    Nat :=
  Nat.add ec53842_1252_1_4744 ec53842_1252_1_4351

@[reducible] noncomputable def ec53842_1252_1_7287 :
    Nat :=
  Nat.add ec53842_1252_1_4545 ec53842_1252_1_4531

@[reducible] noncomputable def ec53842_1252_1_7311 :
    Nat :=
  Nat.add ec53842_1252_1_4392 ec53842_1252_1_4721

@[reducible] noncomputable def ec53842_1252_1_7312 :
    Nat :=
  Nat.add ec53842_1252_1_5136 ec53842_1252_1_4089

@[reducible] noncomputable def ec53842_1252_1_7313 :
    Nat :=
  ec53842_1252_1_5172 ec53842_1252_1_4128

@[reducible] noncomputable def ec53842_1252_1_7347 :
    Nat :=
  Nat.add ec53842_1252_1_4580 ec53842_1252_1_4751

@[reducible] noncomputable def ec53842_1252_1_7367 :
    Nat :=
  Nat.add ec53842_1252_1_4119 ec53842_1252_1_5260

@[reducible] noncomputable def ec53842_1252_1_7368 :
    Nat :=
  Nat.add ec53842_1252_1_4839 ec53842_1252_1_4525

@[reducible] noncomputable def ec53842_1252_1_7369 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  ec53842_1252_1_1152 ec53842_1252_1_6868

@[reducible] noncomputable def ec53842_1252_1_7370 :
    Nat :=
  Nat.add ec53842_1252_1_4029 ec53842_1252_1_5311

@[reducible] noncomputable def ec53842_1252_1_7418 :
    Nat :=
  Nat.add ec53842_1252_1_4648 ec53842_1252_1_4715

@[reducible] noncomputable def ec53842_1252_1_7421 :
    Nat :=
  Nat.mul (nat_lit 10) ec53842_1252_1_7313

@[reducible] noncomputable def ec53842_1252_1_7428 :
    Nat :=
  ec53842_1252_1_80 ec53842_1252_1_7312

@[reducible] noncomputable def ec53842_1252_1_7431 :
    Nat :=
  ec53842_1252_1_287 ec53842_1252_1_7256

@[reducible] noncomputable def ec53842_1252_1_7436 :
    Nat :=
  ec53842_1252_1_151 ec53842_1252_1_7283

@[reducible] noncomputable def ec53842_1252_1_7510 :
    Nat :=
  Nat.mul (nat_lit 8) ec53842_1252_1_7353

@[reducible] noncomputable def ec53842_1252_1_7513 :
    Nat :=
  ec53842_1252_1_311 ec53842_1252_1_7368

@[reducible] noncomputable def ec53842_1252_1_7524 :
    Nat :=
  ec53842_1252_1_64 ec53842_1252_1_7370

@[reducible] noncomputable def ec53842_1252_1_7525 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 309237317631)) ec53842_1252_1_7367

@[reducible] noncomputable def ec53842_1252_1_7526 :
    Nat :=
  ec53842_1252_1_1 ec53842_1252_1_7347

@[reducible] noncomputable def ec53842_1252_1_7543 :
    Nat :=
  Nat.add ec53842_1252_1_4644 ec53842_1252_1_5107

@[reducible] noncomputable def ec53842_1252_1_7549 :
    Nat :=
  Nat.add ec53842_1252_1_4792 ec53842_1252_1_5015

@[reducible] noncomputable def ec53842_1252_1_7560 :
    Nat :=
  ec53842_1252_1_4875 ec53842_1252_1_4995

@[reducible] noncomputable def ec53842_1252_1_7569 :
    Nat :=
  Nat.add ec53842_1252_1_4925 ec53842_1252_1_4852

@[reducible] noncomputable def ec53842_1252_1_7583 :
    Nat :=
  Nat.add ec53842_1252_1_5014 ec53842_1252_1_4831

@[reducible] noncomputable def ec53842_1252_1_7650 :
    Nat :=
  Nat.add ec53842_1252_1_5532 ec53842_1252_1_4180

@[reducible] noncomputable def ec53842_1252_1_7658 :
    Nat :=
  ec53842_1252_1_5172 ec53842_1252_1_4819

@[reducible] noncomputable def ec53842_1252_1_7660 :
    Nat :=
  Nat.add ec53842_1252_1_5075 ec53842_1252_1_4847

@[reducible] noncomputable def ec53842_1252_1_7672 :
    Nat :=
  Nat.mul (nat_lit 200) ec53842_1252_1_7532

@[reducible] noncomputable def ec53842_1252_1_7692 :
    Nat :=
  ec53842_1252_1_221 ec53842_1252_1_7543

@[reducible] noncomputable def ec53842_1252_1_7694 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (c : Nat) ↦ ec53842_1252_1_1152 (ec53842_1252_1_7249 c)

@[reducible] noncomputable def ec53842_1252_1_7705 :
    Nat :=
  ec53842_1252_1_151 ec53842_1252_1_7583

@[reducible] noncomputable def ec53842_1252_1_7708 :
    Nat :=
  ec53842_1252_1_287 ec53842_1252_1_7560

@[reducible] noncomputable def ec53842_1252_1_7712 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (c : Nat) ↦ ec53842_1252_1_773 (ec53842_1252_1_7404 c)

@[reducible] noncomputable def ec53842_1252_1_7716 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (S : Nat) ↦ ec53842_1252_1_1152 (ec53842_1252_1_7282 S)

@[reducible] noncomputable def ec53842_1252_1_7717 :
    Nat :=
  ec53842_1252_1_311 ec53842_1252_1_7569

@[reducible] noncomputable def ec53842_1252_1_7720 :
    Nat :=
  ec53842_1252_1_308 ec53842_1252_1_7549

@[reducible] noncomputable def ec53842_1252_1_7729 :
    Nat :=
  Nat.add ec53842_1252_1_5167 ec53842_1252_1_5009

@[reducible] noncomputable def ec53842_1252_1_7734 :
    Nat :=
  Nat.add ec53842_1252_1_5096 ec53842_1252_1_4956

@[reducible] noncomputable def ec53842_1252_1_7744 :
    Nat :=
  ec53842_1252_1_5040 ec53842_1252_1_5137

@[reducible] noncomputable def ec53842_1252_1_7796 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (c : Nat) ↦ ec53842_1252_1_1152 (ec53842_1252_1_7424 c)

@[reducible] noncomputable def ec53842_1252_1_7812 :
    (ι : Type) → Fintype ι → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (ι : Type) (ec_h0 : Fintype ι) ↦ ec53842_1252_1_1152 (ec53842_1252_1_7414 ι ec_h0)

@[reducible] noncomputable def ec53842_1252_1_7816 :
    Nat :=
  Nat.add ec53842_1252_1_5427 ec53842_1252_1_4788

@[reducible] noncomputable def ec53842_1252_1_7817 :
    Nat :=
  Nat.add ec53842_1252_1_5213 ec53842_1252_1_4956

@[reducible] noncomputable def ec53842_1252_1_7824 :
    Nat :=
  Nat.add ec53842_1252_1_5203 ec53842_1252_1_5009

@[reducible] noncomputable def ec53842_1252_1_7859 :
    Nat :=
  Nat.add ec53842_1252_1_5262 ec53842_1252_1_4918

@[reducible] noncomputable def ec53842_1252_1_7894 :
    Nat :=
  Nat.add ec53842_1252_1_4904 ec53842_1252_1_5384

@[reducible] noncomputable def ec53842_1252_1_7896 :
    Nat :=
  Nat.add ec53842_1252_1_3411 ec53842_1252_1_6482

@[reducible] noncomputable def ec53842_1252_1_7898 :
    Nat :=
  Nat.add ec53842_1252_1_5498 ec53842_1252_1_4857

@[reducible] noncomputable def ec53842_1252_1_7915 :
    Nat :=
  Nat.add ec53842_1252_1_5658 ec53842_1252_1_4585

@[reducible] noncomputable def ec53842_1252_1_7947 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 6422527)) ec53842_1252_1_7816

@[reducible] noncomputable def ec53842_1252_1_7948 :
    Nat :=
  ec53842_1252_1_34 ec53842_1252_1_7859

@[reducible] noncomputable def ec53842_1252_1_7964 :
    Nat :=
  Nat.add ec53842_1252_1_5567 ec53842_1252_1_4902

@[reducible] noncomputable def ec53842_1252_1_7968 :
    Nat :=
  Nat.add ec53842_1252_1_4394 ec53842_1252_1_5983

@[reducible] noncomputable def ec53842_1252_1_7969 :
    Nat :=
  Nat.add ec53842_1252_1_3624 ec53842_1252_1_6518

@[reducible] noncomputable def ec53842_1252_1_7996 :
    Nat :=
  Nat.add ec53842_1252_1_6412 ec53842_1252_1_3772

@[reducible] noncomputable def ec53842_1252_1_8005 :
    Nat :=
  Nat.add ec53842_1252_1_3420 ec53842_1252_1_6568

@[reducible] noncomputable def ec53842_1252_1_8008 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 148) ec53842_1252_1_1104 ec53842_1252_1_7518

@[reducible] noncomputable def ec53842_1252_1_8018 :
    Nat :=
  Nat.add ec53842_1252_1_5530 ec53842_1252_1_4937

@[reducible] noncomputable def ec53842_1252_1_8039 :
    Nat :=
  ec53842_1252_1_1 ec53842_1252_1_7915

@[reducible] noncomputable def ec53842_1252_1_8040 :
    Nat :=
  ec53842_1252_1_308 ec53842_1252_1_7894

@[reducible] noncomputable def ec53842_1252_1_8046 :
    Nat :=
  Nat.add ec53842_1252_1_5296 ec53842_1252_1_5417

@[reducible] noncomputable def ec53842_1252_1_8049 :
    Nat :=
  Nat.add ec53842_1252_1_4572 ec53842_1252_1_5998

@[reducible] noncomputable def ec53842_1252_1_8063 :
    (ι : Type) → Fintype ι → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (ι : Type) (ec_h0 : Fintype ι) (c : Nat) ↦ ec53842_1252_1_773 (ec53842_1252_1_7810 ι ec_h0 c)

@[reducible] noncomputable def ec53842_1252_1_8069 :
    Nat :=
  Nat.add ec53842_1252_1_6535 ec53842_1252_1_3790

@[reducible] noncomputable def ec53842_1252_1_8077 :
    Nat :=
  Nat.add ec53842_1252_1_5875 ec53842_1252_1_4854

@[reducible] noncomputable def ec53842_1252_1_8091 :
    Nat :=
  Nat.add ec53842_1252_1_5391 ec53842_1252_1_5316

@[reducible] noncomputable def ec53842_1252_1_8102 :
    Nat :=
  ec53842_1252_1_104 ec53842_1252_1_8005

@[reducible] noncomputable def ec53842_1252_1_8112 :
    Nat :=
  ec53842_1252_1_151 ec53842_1252_1_7968

@[reducible] noncomputable def ec53842_1252_1_8116 :
    Nat :=
  ec53842_1252_1_151 ec53842_1252_1_7964

@[reducible] noncomputable def ec53842_1252_1_8118 :
    Nat :=
  ec53842_1252_1_311 ec53842_1252_1_8018

@[reducible] noncomputable def ec53842_1252_1_8120 :
    Nat :=
  ec53842_1252_1_81 ec53842_1252_1_7969

@[reducible] noncomputable def ec53842_1252_1_8141 :
    Nat :=
  Nat.add ec53842_1252_1_4842 ec53842_1252_1_5951

@[reducible] noncomputable def ec53842_1252_1_8161 :
    Nat :=
  Nat.add ec53842_1252_1_3742 ec53842_1252_1_6658

@[reducible] noncomputable def ec53842_1252_1_8167 :
    Nat :=
  Nat.add ec53842_1252_1_5939 ec53842_1252_1_4828

@[reducible] noncomputable def ec53842_1252_1_8168 :
    Nat :=
  Nat.add ec53842_1252_1_5862 ec53842_1252_1_4915

@[reducible] noncomputable def ec53842_1252_1_8169 :
    Nat :=
  ec53842_1252_1_311 ec53842_1252_1_8049

@[reducible] noncomputable def ec53842_1252_1_8175 :
    Nat :=
  ec53842_1252_1_271 ec53842_1252_1_8091

@[reducible] noncomputable def ec53842_1252_1_8190 :
    Nat :=
  Nat.add ec53842_1252_1_3734 ec53842_1252_1_6840

@[reducible] noncomputable def ec53842_1252_1_8191 :
    Nat :=
  Nat.add ec53842_1252_1_5558 ec53842_1252_1_5367

@[reducible] noncomputable def ec53842_1252_1_8205 :
    Nat :=
  Nat.add ec53842_1252_1_5529 ec53842_1252_1_5365

@[reducible] noncomputable def ec53842_1252_1_8226 :
    Nat :=
  Nat.add ec53842_1252_1_4646 ec53842_1252_1_6267

@[reducible] noncomputable def ec53842_1252_1_8233 :
    Nat :=
  ec53842_1252_1_282 ec53842_1252_1_8168

@[reducible] noncomputable def ec53842_1252_1_8238 :
    Nat :=
  ec53842_1252_1_1 ec53842_1252_1_8161

@[reducible] noncomputable def ec53842_1252_1_8239 :
    Nat :=
  ec53842_1252_1_1 ec53842_1252_1_8141

@[reducible] noncomputable def ec53842_1252_1_8242 :
    Nat :=
  Nat.add ec53842_1252_1_5714 ec53842_1252_1_5463

@[reducible] noncomputable def ec53842_1252_1_8244 :
    (ι : Type) → Fintype ι → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C : Nat) ↦ ec53842_1252_1_1152 (ec53842_1252_1_7953 ι ec_h0 C)

@[reducible] noncomputable def ec53842_1252_1_8273 :
    Nat :=
  Nat.add ec53842_1252_1_6788 ec53842_1252_1_3844

@[reducible] noncomputable def ec53842_1252_1_8286 :
    Nat :=
  Nat.add ec53842_1252_1_6193 ec53842_1252_1_4828

@[reducible] noncomputable def ec53842_1252_1_8288 :
    Nat :=
  Nat.add ec53842_1252_1_6438 ec53842_1252_1_4467

@[reducible] noncomputable def ec53842_1252_1_8292 :
    Nat :=
  Nat.add ec53842_1252_1_3730 ec53842_1252_1_6922

@[reducible] noncomputable def ec53842_1252_1_8298 :
    Nat :=
  Nat.add ec53842_1252_1_4411 ec53842_1252_1_6439

@[reducible] noncomputable def ec53842_1252_1_8309 :
    Nat :=
  ec53842_1252_1_44 ec53842_1252_1_8226

@[reducible] noncomputable def ec53842_1252_1_8312 :
    Nat :=
  ec53842_1252_1_1 ec53842_1252_1_8190

@[reducible] noncomputable def ec53842_1252_1_8313 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 48)) ec53842_1252_1_8205

@[reducible] noncomputable def ec53842_1252_1_8317 :
    (ι : Type) → Fintype ι → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c : Nat) ↦ ec53842_1252_1_1152 (ec53842_1252_1_8014 ι ec_h0 C c)

@[reducible] noncomputable def ec53842_1252_1_8356 :
    Nat :=
  Nat.add ec53842_1252_1_5863 ec53842_1252_1_5339

@[reducible] noncomputable def ec53842_1252_1_8357 :
    Nat :=
  Nat.add ec53842_1252_1_6517 ec53842_1252_1_4583

@[reducible] noncomputable def ec53842_1252_1_8384 :
    Nat :=
  ec53842_1252_1_104 ec53842_1252_1_8273

@[reducible] noncomputable def ec53842_1252_1_8385 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 562949953421311)) ec53842_1252_1_8242

@[reducible] noncomputable def ec53842_1252_1_8391 :
    Nat :=
  ec53842_1252_1_80 ec53842_1252_1_8288

@[reducible] noncomputable def ec53842_1252_1_8392 :
    Nat :=
  ec53842_1252_1_104 ec53842_1252_1_8292

@[reducible] noncomputable def ec53842_1252_1_8422 :
    Nat :=
  Nat.add ec53842_1252_1_6836 ec53842_1252_1_4308

@[reducible] noncomputable def ec53842_1252_1_8423 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  ec53842_1252_1_1152 ec53842_1252_1_8105

@[reducible] noncomputable def ec53842_1252_1_8432 :
    Nat :=
  Nat.add ec53842_1252_1_5923 ec53842_1252_1_5339

@[reducible] noncomputable def ec53842_1252_1_8437 :
    Nat :=
  Nat.add ec53842_1252_1_6866 ec53842_1252_1_4167

@[reducible] noncomputable def ec53842_1252_1_8443 :
    Nat :=
  Nat.add ec53842_1252_1_6514 ec53842_1252_1_4726

@[reducible] noncomputable def ec53842_1252_1_8455 :
    Nat :=
  ec53842_1252_1_1 ec53842_1252_1_8357

@[reducible] noncomputable def ec53842_1252_1_8458 :
    Nat :=
  Nat.add ec53842_1252_1_7161 ec53842_1252_1_3793

@[reducible] noncomputable def ec53842_1252_1_8480 :
    Nat :=
  Nat.add ec53842_1252_1_5814 ec53842_1252_1_5672

@[reducible] noncomputable def ec53842_1252_1_8497 :
    Nat :=
  Nat.add ec53842_1252_1_3698 ec53842_1252_1_7271

@[reducible] noncomputable def ec53842_1252_1_8506 :
    Nat :=
  Nat.add ec53842_1252_1_4073 ec53842_1252_1_7039

@[reducible] noncomputable def ec53842_1252_1_8514 :
    Nat :=
  ec53842_1252_1_104 ec53842_1252_1_8422

@[reducible] noncomputable def ec53842_1252_1_8529 :
    Nat :=
  Nat.add ec53842_1252_1_4148 ec53842_1252_1_7129

@[reducible] noncomputable def ec53842_1252_1_8530 :
    Nat :=
  Nat.add ec53842_1252_1_5154 ec53842_1252_1_6490

@[reducible] noncomputable def ec53842_1252_1_8534 :
    Nat :=
  Nat.add ec53842_1252_1_4900 ec53842_1252_1_6632

@[reducible] noncomputable def ec53842_1252_1_8536 :
    Nat :=
  Nat.add ec53842_1252_1_7311 ec53842_1252_1_3936

@[reducible] noncomputable def ec53842_1252_1_8560 :
    Nat :=
  ec53842_1252_1_1 ec53842_1252_1_8506

@[reducible] noncomputable def ec53842_1252_1_8568 :
    Nat :=
  ec53842_1252_1_311 ec53842_1252_1_8497

@[reducible] noncomputable def ec53842_1252_1_8578 :
    Nat :=
  Nat.add ec53842_1252_1_5817 ec53842_1252_1_5996

@[reducible] noncomputable def ec53842_1252_1_8589 :
    Nat :=
  Nat.add ec53842_1252_1_5873 ec53842_1252_1_6005

@[reducible] noncomputable def ec53842_1252_1_8599 :
    Nat :=
  Nat.add ec53842_1252_1_5679 ec53842_1252_1_6109

@[reducible] noncomputable def ec53842_1252_1_8609 :
    Nat :=
  ec53842_1252_1_104 ec53842_1252_1_8536

@[reducible] noncomputable def ec53842_1252_1_8611 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 68719476734)) ec53842_1252_1_8534

@[reducible] noncomputable def ec53842_1252_1_8618 :
    Nat :=
  Nat.add ec53842_1252_1_5702 ec53842_1252_1_6189

@[reducible] noncomputable def ec53842_1252_1_8640 :
    Nat :=
  Nat.add ec53842_1252_1_7049 ec53842_1252_1_4569

@[reducible] noncomputable def ec53842_1252_1_8643 :
    Nat :=
  Nat.add ec53842_1252_1_5106 ec53842_1252_1_6693

@[reducible] noncomputable def ec53842_1252_1_8644 :
    Nat :=
  Nat.add ec53842_1252_1_6493 ec53842_1252_1_5367

@[reducible] noncomputable def ec53842_1252_1_8652 :
    Nat :=
  Nat.add ec53842_1252_1_5973 ec53842_1252_1_5944

@[reducible] noncomputable def ec53842_1252_1_8667 :
    Nat :=
  ec53842_1252_1_287 ec53842_1252_1_8578

@[reducible] noncomputable def ec53842_1252_1_8670 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (c : Nat) ↦ ec53842_1252_1_1152 (ec53842_1252_1_8414 c)

@[reducible] noncomputable def ec53842_1252_1_8678 :
    Nat :=
  ec53842_1252_1_287 ec53842_1252_1_8589

@[reducible] noncomputable def ec53842_1252_1_8695 :
    Nat :=
  Nat.add ec53842_1252_1_6357 ec53842_1252_1_5640

@[reducible] noncomputable def ec53842_1252_1_8698 :
    Nat :=
  Nat.add ec53842_1252_1_6362 ec53842_1252_1_5694

@[reducible] noncomputable def ec53842_1252_1_8703 :
    Nat :=
  Nat.add ec53842_1252_1_7431 ec53842_1252_1_4166

@[reducible] noncomputable def ec53842_1252_1_8722 :
    Nat :=
  ec53842_1252_1_156 ec53842_1252_1_8643

@[reducible] noncomputable def ec53842_1252_1_8733 :
    Nat :=
  ec53842_1252_1_104 ec53842_1252_1_8640

@[reducible] noncomputable def ec53842_1252_1_8741 :
    Nat :=
  ec53842_1252_1_184 ec53842_1252_1_8618

@[reducible] noncomputable def ec53842_1252_1_8760 :
    Nat :=
  Nat.add ec53842_1252_1_5121 ec53842_1252_1_6899

@[reducible] noncomputable def ec53842_1252_1_8786 :
    Nat :=
  Nat.add ec53842_1252_1_6928 ec53842_1252_1_5061

@[reducible] noncomputable def ec53842_1252_1_8790 :
    Nat :=
  Nat.add ec53842_1252_1_7896 ec53842_1252_1_3363

@[reducible] noncomputable def ec53842_1252_1_8794 :
    Nat :=
  ec53842_1252_1_301 ec53842_1252_1_8698

@[reducible] noncomputable def ec53842_1252_1_8799 :
    Nat :=
  ec53842_1252_1_301 ec53842_1252_1_8695

@[reducible] noncomputable def ec53842_1252_1_8827 :
    Nat :=
  Nat.add ec53842_1252_1_5210 ec53842_1252_1_6959

@[reducible] noncomputable def ec53842_1252_1_8832 :
    Nat :=
  Nat.add ec53842_1252_1_7708 ec53842_1252_1_3979

@[reducible] noncomputable def ec53842_1252_1_8849 :
    Nat :=
  ec53842_1252_1_32 ec53842_1252_1_8760

@[reducible] noncomputable def ec53842_1252_1_8855 :
    Nat :=
  ec53842_1252_1_104 ec53842_1252_1_8786

@[reducible] noncomputable def ec53842_1252_1_8864 :
    Nat :=
  Nat.add ec53842_1252_1_6388 ec53842_1252_1_6100

@[reducible] noncomputable def ec53842_1252_1_8880 :
    Nat :=
  ec53842_1252_1_5764 ec53842_1252_1_6670

@[reducible] noncomputable def ec53842_1252_1_8906 :
    Nat :=
  ec53842_1252_1_282 ec53842_1252_1_8827

@[reducible] noncomputable def ec53842_1252_1_8910 :
    (ι : Type) → Fintype ι → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (ι : Type) (ec_h0 : Fintype ι) (c : Nat) ↦ ec53842_1252_1_1152 (ec53842_1252_1_8665 ι ec_h0 c)

@[reducible] noncomputable def ec53842_1252_1_8925 :
    Nat :=
  Nat.add ec53842_1252_1_6096 ec53842_1252_1_6449

@[reducible] noncomputable def ec53842_1252_1_8939 :
    Nat :=
  ec53842_1252_1_6407 ec53842_1252_1_6200

@[reducible] noncomputable def ec53842_1252_1_8942 :
    Nat :=
  ec53842_1252_1_21 ec53842_1252_1_8864

@[reducible] noncomputable def ec53842_1252_1_8949 :
    Nat :=
  ec53842_1252_1_112 ec53842_1252_1_8880

@[reducible] noncomputable def ec53842_1252_1_8959 :
    Nat :=
  Nat.add ec53842_1252_1_6305 ec53842_1252_1_6419

@[reducible] noncomputable def ec53842_1252_1_8966 :
    Nat :=
  Nat.add ec53842_1252_1_6250 ec53842_1252_1_6486

@[reducible] noncomputable def ec53842_1252_1_8985 :
    Nat :=
  ec53842_1252_1_248 ec53842_1252_1_8939

@[reducible] noncomputable def ec53842_1252_1_8991 :
    Nat :=
  ec53842_1252_1_192 ec53842_1252_1_8925

@[reducible] noncomputable def ec53842_1252_1_9185 :
    Nat :=
  Nat.add ec53842_1252_1_6841 ec53842_1252_1_6587

@[reducible] noncomputable def ec53842_1252_1_9198 :
    Nat :=
  Nat.add ec53842_1252_1_6821 ec53842_1252_1_6588

@[reducible] noncomputable def ec53842_1252_1_9199 :
    Nat :=
  Nat.add ec53842_1252_1_5358 ec53842_1252_1_7729

@[reducible] noncomputable def ec53842_1252_1_9203 :
    Nat :=
  Nat.add ec53842_1252_1_7947 ec53842_1252_1_5031

@[reducible] noncomputable def ec53842_1252_1_9204 :
    Nat :=
  Nat.add ec53842_1252_1_5343 ec53842_1252_1_7734

@[reducible] noncomputable def ec53842_1252_1_9251 :
    Nat :=
  Nat.add ec53842_1252_1_7137 ec53842_1252_1_6319

@[reducible] noncomputable def ec53842_1252_1_9253 :
    Nat :=
  Nat.add ec53842_1252_1_6195 ec53842_1252_1_7275

@[reducible] noncomputable def ec53842_1252_1_9254 :
    Nat :=
  ec53842_1252_1_164 ec53842_1252_1_9185

@[reducible] noncomputable def ec53842_1252_1_9259 :
    Nat :=
  ec53842_1252_1_192 ec53842_1252_1_9198

@[reducible] noncomputable def ec53842_1252_1_9264 :
    Nat :=
  ec53842_1252_1_214 ec53842_1252_1_9199

@[reducible] noncomputable def ec53842_1252_1_9269 :
    Nat :=
  ec53842_1252_1_118 ec53842_1252_1_9204

@[reducible] noncomputable def ec53842_1252_1_9282 :
    Nat :=
  ec53842_1252_1_6156 ec53842_1252_1_7472

@[reducible] noncomputable def ec53842_1252_1_9283 :
    Nat :=
  Nat.add ec53842_1252_1_5506 ec53842_1252_1_7824

@[reducible] noncomputable def ec53842_1252_1_9285 :
    Nat :=
  Nat.add ec53842_1252_1_8046 ec53842_1252_1_5083

@[reducible] noncomputable def ec53842_1252_1_9289 :
    Nat :=
  Nat.add ec53842_1252_1_5553 ec53842_1252_1_7817

@[reducible] noncomputable def ec53842_1252_1_9295 :
    Nat :=
  Nat.add ec53842_1252_1_8298 ec53842_1252_1_4676

@[reducible] noncomputable def ec53842_1252_1_9304 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 2099)) ec53842_1252_1_9253

@[reducible] noncomputable def ec53842_1252_1_9307 :
    Nat :=
  ec53842_1252_1_21 ec53842_1252_1_9251

@[reducible] noncomputable def ec53842_1252_1_9324 :
    Nat :=
  Nat.add ec53842_1252_1_5969 ec53842_1252_1_7650

@[reducible] noncomputable def ec53842_1252_1_9333 :
    Nat :=
  ec53842_1252_1_248 ec53842_1252_1_9285

@[reducible] noncomputable def ec53842_1252_1_9334 :
    Nat :=
  ec53842_1252_1_26 ec53842_1252_1_9289

@[reducible] noncomputable def ec53842_1252_1_9336 :
    Nat :=
  ec53842_1252_1_26 ec53842_1252_1_9283

@[reducible] noncomputable def ec53842_1252_1_9338 :
    Nat :=
  ec53842_1252_1_104 ec53842_1252_1_9282

@[reducible] noncomputable def ec53842_1252_1_9348 :
    Nat :=
  Nat.add ec53842_1252_1_6604 ec53842_1252_1_7273

@[reducible] noncomputable def ec53842_1252_1_9359 :
    Nat :=
  Nat.add ec53842_1252_1_7044 ec53842_1252_1_6861

@[reducible] noncomputable def ec53842_1252_1_9371 :
    Nat :=
  ec53842_1252_1_218 ec53842_1252_1_9324

@[reducible] noncomputable def ec53842_1252_1_9385 :
    Nat :=
  Nat.add ec53842_1252_1_6555 ec53842_1252_1_7420

@[reducible] noncomputable def ec53842_1252_1_9386 :
    Nat :=
  Nat.add ec53842_1252_1_5191 ec53842_1252_1_8233

@[reducible] noncomputable def ec53842_1252_1_9388 :
    Nat :=
  ec53842_1252_1_192 ec53842_1252_1_9359

@[reducible] noncomputable def ec53842_1252_1_9396 :
    Nat :=
  ec53842_1252_1_192 ec53842_1252_1_9348

@[reducible] noncomputable def ec53842_1252_1_9402 :
    Nat :=
  Nat.add ec53842_1252_1_7385 ec53842_1252_1_6661

@[reducible] noncomputable def ec53842_1252_1_9403 :
    Nat :=
  Nat.add ec53842_1252_1_7417 ec53842_1252_1_6738

@[reducible] noncomputable def ec53842_1252_1_9419 :
    Nat :=
  ec53842_1252_1_287 ec53842_1252_1_9385

@[reducible] noncomputable def ec53842_1252_1_9428 :
    Nat :=
  Nat.add ec53842_1252_1_7418 ec53842_1252_1_6771

@[reducible] noncomputable def ec53842_1252_1_9434 :
    Nat :=
  Nat.add ec53842_1252_1_6121 ec53842_1252_1_7898

@[reducible] noncomputable def ec53842_1252_1_9447 :
    Nat :=
  ec53842_1252_1_124 ec53842_1252_1_9403

@[reducible] noncomputable def ec53842_1252_1_9452 :
    Nat :=
  ec53842_1252_1_124 ec53842_1252_1_9402

@[reducible] noncomputable def ec53842_1252_1_9454 :
    Nat :=
  Nat.add ec53842_1252_1_6582 ec53842_1252_1_7642

@[reducible] noncomputable def ec53842_1252_1_9460 :
    Nat :=
  Nat.add ec53842_1252_1_6063 ec53842_1252_1_8012

@[reducible] noncomputable def ec53842_1252_1_9463 :
    Nat :=
  Nat.add ec53842_1252_1_7744 ec53842_1252_1_6472

@[reducible] noncomputable def ec53842_1252_1_9475 :
    Nat :=
  ec53842_1252_1_303 ec53842_1252_1_9434

@[reducible] noncomputable def ec53842_1252_1_9486 :
    Nat :=
  Nat.add ec53842_1252_1_7967 ec53842_1252_1_6247

@[reducible] noncomputable def ec53842_1252_1_9490 :
    Nat :=
  Nat.add ec53842_1252_1_6882 ec53842_1252_1_7525

@[reducible] noncomputable def ec53842_1252_1_9491 :
    Nat :=
  Nat.add ec53842_1252_1_6053 ec53842_1252_1_8077

@[reducible] noncomputable def ec53842_1252_1_9499 :
    Nat :=
  Nat.add ec53842_1252_1_6941 ec53842_1252_1_7524

@[reducible] noncomputable def ec53842_1252_1_9500 :
    Nat :=
  ec53842_1252_1_282 ec53842_1252_1_9463

@[reducible] noncomputable def ec53842_1252_1_9502 :
    Nat :=
  ec53842_1252_1_112 ec53842_1252_1_9460

@[reducible] noncomputable def ec53842_1252_1_9521 :
    Nat :=
  Nat.add ec53842_1252_1_7919 ec53842_1252_1_6487

@[reducible] noncomputable def ec53842_1252_1_9523 :
    Nat :=
  Nat.add ec53842_1252_1_7421 ec53842_1252_1_7205

@[reducible] noncomputable def ec53842_1252_1_9529 :
    Nat :=
  Nat.add ec53842_1252_1_5592 ec53842_1252_1_8385

@[reducible] noncomputable def ec53842_1252_1_9535 :
    Nat :=
  Nat.add ec53842_1252_1_8052 ec53842_1252_1_6247

@[reducible] noncomputable def ec53842_1252_1_9541 :
    Nat :=
  ec53842_1252_1_131 ec53842_1252_1_9486

@[reducible] noncomputable def ec53842_1252_1_9542 :
    Nat :=
  ec53842_1252_1_26 ec53842_1252_1_9491

@[reducible] noncomputable def ec53842_1252_1_9574 :
    Nat :=
  ec53842_1252_1_21 ec53842_1252_1_9523

@[reducible] noncomputable def ec53842_1252_1_9580 :
    Nat :=
  ec53842_1252_1_131 ec53842_1252_1_9535

@[reducible] noncomputable def ec53842_1252_1_9583 :
    Nat :=
  ec53842_1252_1_286 ec53842_1252_1_9521

@[reducible] noncomputable def ec53842_1252_1_9593 :
    Nat :=
  Nat.add ec53842_1252_1_7658 ec53842_1252_1_7038

@[reducible] noncomputable def ec53842_1252_1_9611 :
    Nat :=
  Nat.add ec53842_1252_1_7122 ec53842_1252_1_7660

@[reducible] noncomputable def ec53842_1252_1_9632 :
    Nat :=
  Nat.add ec53842_1252_1_6140 ec53842_1252_1_8356

@[reducible] noncomputable def ec53842_1252_1_9634 :
    Nat :=
  Nat.add ec53842_1252_1_5946 ec53842_1252_1_8443

@[reducible] noncomputable def ec53842_1252_1_9651 :
    Nat :=
  ec53842_1252_1_192 ec53842_1252_1_9593

@[reducible] noncomputable def ec53842_1252_1_9669 :
    Nat :=
  Nat.add ec53842_1252_1_8799 ec53842_1252_1_5175

@[reducible] noncomputable def ec53842_1252_1_9677 :
    Nat :=
  Nat.add ec53842_1252_1_8794 ec53842_1252_1_5197

@[reducible] noncomputable def ec53842_1252_1_9683 :
    Nat :=
  Nat.add ec53842_1252_1_7460 ec53842_1252_1_7460

@[reducible] noncomputable def ec53842_1252_1_9690 :
    Nat :=
  ec53842_1252_1_250 ec53842_1252_1_9632

@[reducible] noncomputable def ec53842_1252_1_9696 :
    Nat :=
  ec53842_1252_1_1 ec53842_1252_1_9634

@[reducible] noncomputable def ec53842_1252_1_9698 :
    Nat :=
  Nat.add ec53842_1252_1_5747 ec53842_1252_1_8599

@[reducible] noncomputable def ec53842_1252_1_9710 :
    Nat :=
  Nat.add ec53842_1252_1_6673 ec53842_1252_1_8167

@[reducible] noncomputable def ec53842_1252_1_9714 :
    Nat :=
  Nat.add ec53842_1252_1_6458 ec53842_1252_1_8286

@[reducible] noncomputable def ec53842_1252_1_9724 :
    Nat :=
  Nat.add ec53842_1252_1_6545 ec53842_1252_1_8191

@[reducible] noncomputable def ec53842_1252_1_9750 :
    Nat :=
  Nat.add ec53842_1252_1_6370 ec53842_1252_1_8432

@[reducible] noncomputable def ec53842_1252_1_9757 :
    Nat :=
  Nat.add ec53842_1252_1_7468 ec53842_1252_1_7672

@[reducible] noncomputable def ec53842_1252_1_9763 :
    Nat :=
  ec53842_1252_1_242 ec53842_1252_1_9714

@[reducible] noncomputable def ec53842_1252_1_9766 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 42949351833599)) ec53842_1252_1_9724

@[reducible] noncomputable def ec53842_1252_1_9772 :
    Nat :=
  ec53842_1252_1_300 ec53842_1252_1_9710

@[reducible] noncomputable def ec53842_1252_1_9784 :
    Nat :=
  Nat.add ec53842_1252_1_8102 ec53842_1252_1_6986

@[reducible] noncomputable def ec53842_1252_1_9795 :
    Nat :=
  ec53842_1252_1_287 ec53842_1252_1_9757

@[reducible] noncomputable def ec53842_1252_1_9796 :
    Nat :=
  ec53842_1252_1_287 ec53842_1252_1_9750

@[reducible] noncomputable def ec53842_1252_1_9809 :
    Nat :=
  Nat.add ec53842_1252_1_8530 ec53842_1252_1_6373

@[reducible] noncomputable def ec53842_1252_1_9815 :
    Nat :=
  Nat.add ec53842_1252_1_6767 ec53842_1252_1_8309

@[reducible] noncomputable def ec53842_1252_1_9820 :
    Nat :=
  ec53842_1252_1_7704 ec53842_1252_1_7652

@[reducible] noncomputable def ec53842_1252_1_9853 :
    Nat :=
  Nat.add ec53842_1252_1_8120 ec53842_1252_1_7233

@[reducible] noncomputable def ec53842_1252_1_9861 :
    Nat :=
  ec53842_1252_1_36 ec53842_1252_1_9809

@[reducible] noncomputable def ec53842_1252_1_9868 :
    Nat :=
  Nat.add ec53842_1252_1_7104 ec53842_1252_1_8239

@[reducible] noncomputable def ec53842_1252_1_9872 :
    Nat :=
  Nat.add ec53842_1252_1_6872 ec53842_1252_1_8391

@[reducible] noncomputable def ec53842_1252_1_9875 :
    Nat :=
  Nat.add ec53842_1252_1_8312 ec53842_1252_1_6990

@[reducible] noncomputable def ec53842_1252_1_9900 :
    Nat :=
  Nat.add ec53842_1252_1_7752 ec53842_1252_1_7830

@[reducible] noncomputable def ec53842_1252_1_9908 :
    Nat :=
  Nat.add ec53842_1252_1_8112 ec53842_1252_1_7436

@[reducible] noncomputable def ec53842_1252_1_9911 :
    Nat :=
  Nat.add ec53842_1252_1_8039 ec53842_1252_1_7526

@[reducible] noncomputable def ec53842_1252_1_9919 :
    Nat :=
  Nat.add ec53842_1252_1_8392 ec53842_1252_1_7108

@[reducible] noncomputable def ec53842_1252_1_9922 :
    Nat :=
  Nat.add ec53842_1252_1_7428 ec53842_1252_1_8175

@[reducible] noncomputable def ec53842_1252_1_9926 :
    Nat :=
  Nat.add ec53842_1252_1_8716 ec53842_1252_1_6477

@[reducible] noncomputable def ec53842_1252_1_9928 :
    Nat :=
  Nat.add ec53842_1252_1_7948 ec53842_1252_1_7707

@[reducible] noncomputable def ec53842_1252_1_9931 :
    Nat :=
  Nat.add ec53842_1252_1_8154 ec53842_1252_1_7510

@[reducible] noncomputable def ec53842_1252_1_9937 :
    Nat :=
  ec53842_1252_1_148 ec53842_1252_1_9900

@[reducible] noncomputable def ec53842_1252_1_9951 :
    Nat :=
  Nat.add ec53842_1252_1_8323 ec53842_1252_1_7324

@[reducible] noncomputable def ec53842_1252_1_9952 :
    Nat :=
  Nat.add ec53842_1252_1_7761 ec53842_1252_1_7962

@[reducible] noncomputable def ec53842_1252_1_9955 :
    Nat :=
  Nat.add ec53842_1252_1_7376 ec53842_1252_1_8241

@[reducible] noncomputable def ec53842_1252_1_9956 :
    Nat :=
  Nat.add ec53842_1252_1_7720 ec53842_1252_1_8040

@[reducible] noncomputable def ec53842_1252_1_9958 :
    Nat :=
  Nat.add ec53842_1252_1_7739 ec53842_1252_1_7977

@[reducible] noncomputable def ec53842_1252_1_9959 :
    Nat :=
  Nat.add ec53842_1252_1_6679 ec53842_1252_1_8644

@[reducible] noncomputable def ec53842_1252_1_9960 :
    Nat :=
  Nat.add ec53842_1252_1_8169 ec53842_1252_1_7513

@[reducible] noncomputable def ec53842_1252_1_9969 :
    Nat :=
  Nat.add ec53842_1252_1_7705 ec53842_1252_1_8116

@[reducible] noncomputable def ec53842_1252_1_9972 :
    Nat :=
  Nat.add ec53842_1252_1_7717 ec53842_1252_1_8118

@[reducible] noncomputable def ec53842_1252_1_9973 :
    Nat :=
  Nat.add ec53842_1252_1_6996 ec53842_1252_1_8560

@[reducible] noncomputable def ec53842_1252_1_9980 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 2814728721766809599)) ec53842_1252_1_9959

@[reducible] noncomputable def ec53842_1252_1_9981 :
    Nat :=
  ec53842_1252_1_153 ec53842_1252_1_9952

@[reducible] noncomputable def ec53842_1252_1_9985 :
    Nat :=
  ec53842_1252_1_151 ec53842_1252_1_9955

@[reducible] noncomputable def ec53842_1252_1_9987 :
    Nat :=
  ec53842_1252_1_81 ec53842_1252_1_9958

@[reducible] noncomputable def ec53842_1252_1_10779 :
    Nat :=
  Nat.add ec53842_1252_1_8437 ec53842_1252_1_9880

@[reducible] noncomputable def ec53842_1252_1_10780 :
    Nat :=
  Nat.add ec53842_1252_1_8455 ec53842_1252_1_9875

@[reducible] noncomputable def ec53842_1252_1_10781 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 85394701834899)) ec53842_1252_1_10766

@[reducible] noncomputable def ec53842_1252_1_10782 :
    Nat :=
  Nat.add ec53842_1252_1_8792 ec53842_1252_1_9696

@[reducible] noncomputable def ec53842_1252_1_10785 :
    Nat :=
  Nat.add ec53842_1252_1_8790 ec53842_1252_1_9698

@[reducible] noncomputable def ec53842_1252_1_10787 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 5596427241108275199)) ec53842_1252_1_10773

@[reducible] noncomputable def ec53842_1252_1_10788 :
    Nat :=
  Nat.add ec53842_1252_1_8238 ec53842_1252_1_9973

@[reducible] noncomputable def ec53842_1252_1_10795 :
    Nat :=
  Nat.add ec53842_1252_1_8069 ec53842_1252_1_10051

@[reducible] noncomputable def ec53842_1252_1_10797 :
    Nat :=
  Nat.add ec53842_1252_1_6511 ec53842_1252_1_10378

@[reducible] noncomputable def ec53842_1252_1_10801 :
    Nat :=
  Nat.add ec53842_1252_1_9342 ec53842_1252_1_9338

@[reducible] noncomputable def ec53842_1252_1_10802 :
    Nat :=
  Nat.add ec53842_1252_1_8514 ec53842_1252_1_9932

@[reducible] noncomputable def ec53842_1252_1_10805 :
    Nat :=
  Nat.add ec53842_1252_1_8733 ec53842_1252_1_9808

@[reducible] noncomputable def ec53842_1252_1_10806 :
    Nat :=
  Nat.add ec53842_1252_1_9318 ec53842_1252_1_9380

@[reducible] noncomputable def ec53842_1252_1_10809 :
    Nat :=
  Nat.add ec53842_1252_1_7109 ec53842_1252_1_10316

@[reducible] noncomputable def ec53842_1252_1_10810 :
    Nat :=
  Nat.add ec53842_1252_1_8855 ec53842_1252_1_9784

@[reducible] noncomputable def ec53842_1252_1_10812 :
    Nat :=
  Nat.add ec53842_1252_1_9445 ec53842_1252_1_9254

@[reducible] noncomputable def ec53842_1252_1_10819 :
    Nat :=
  Nat.add ec53842_1252_1_9732 ec53842_1252_1_8949

@[reducible] noncomputable def ec53842_1252_1_10822 :
    Nat :=
  Nat.add ec53842_1252_1_8609 ec53842_1252_1_9919

@[reducible] noncomputable def ec53842_1252_1_10823 :
    Nat :=
  ec53842_1252_1_194 ec53842_1252_1_10806

@[reducible] noncomputable def ec53842_1252_1_10826 :
    Nat :=
  Nat.add ec53842_1252_1_8722 ec53842_1252_1_9868

@[reducible] noncomputable def ec53842_1252_1_10832 :
    Nat :=
  Nat.add ec53842_1252_1_8593 ec53842_1252_1_9951

@[reducible] noncomputable def ec53842_1252_1_10834 :
    Nat :=
  Nat.add ec53842_1252_1_5762 ec53842_1252_1_10531

@[reducible] noncomputable def ec53842_1252_1_10836 :
    Nat :=
  Nat.add ec53842_1252_1_6496 ec53842_1252_1_10448

@[reducible] noncomputable def ec53842_1252_1_10839 :
    Nat :=
  Nat.add ec53842_1252_1_8899 ec53842_1252_1_9853

@[reducible] noncomputable def ec53842_1252_1_10841 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 4093199)) ec53842_1252_1_10832

@[reducible] noncomputable def ec53842_1252_1_10844 :
    Nat :=
  Nat.add ec53842_1252_1_8764 ec53842_1252_1_9931

@[reducible] noncomputable def ec53842_1252_1_10846 :
    Nat :=
  ec53842_1252_1_43 ec53842_1252_1_10836

@[reducible] noncomputable def ec53842_1252_1_10847 :
    Nat :=
  Nat.add ec53842_1252_1_8824 ec53842_1252_1_9926

@[reducible] noncomputable def ec53842_1252_1_10851 :
    Nat :=
  Nat.add ec53842_1252_1_9016 ec53842_1252_1_9820

@[reducible] noncomputable def ec53842_1252_1_10853 :
    Nat :=
  Nat.add ec53842_1252_1_8849 ec53842_1252_1_9924

@[reducible] noncomputable def ec53842_1252_1_10855 :
    Nat :=
  ec53842_1252_1_185 ec53842_1252_1_10844

@[reducible] noncomputable def ec53842_1252_1_10859 :
    Nat :=
  Nat.add ec53842_1252_1_9307 ec53842_1252_1_9574

@[reducible] noncomputable def ec53842_1252_1_10864 :
    Nat :=
  ec53842_1252_1_125 ec53842_1252_1_10847

@[reducible] noncomputable def ec53842_1252_1_10866 :
    Nat :=
  Nat.add ec53842_1252_1_8034 ec53842_1252_1_10246

@[reducible] noncomputable def ec53842_1252_1_10868 :
    Nat :=
  ec53842_1252_1_206 ec53842_1252_1_10851

@[reducible] noncomputable def ec53842_1252_1_10873 :
    Nat :=
  Nat.add ec53842_1252_1_9240 ec53842_1252_1_9683

@[reducible] noncomputable def ec53842_1252_1_10874 :
    Nat :=
  ec53842_1252_1_7335 ec53842_1252_1_10400

@[reducible] noncomputable def ec53842_1252_1_10877 :
    Nat :=
  Nat.add ec53842_1252_1_7692 ec53842_1252_1_10327

@[reducible] noncomputable def ec53842_1252_1_10880 :
    Nat :=
  Nat.add ec53842_1252_1_9333 ec53842_1252_1_9611

@[reducible] noncomputable def ec53842_1252_1_10881 :
    Nat :=
  Nat.add ec53842_1252_1_7554 ec53842_1252_1_10365

@[reducible] noncomputable def ec53842_1252_1_10885 :
    Nat :=
  ec53842_1252_1_294 ec53842_1252_1_10874

@[reducible] noncomputable def ec53842_1252_1_10887 :
    Nat :=
  ec53842_1252_1_206 ec53842_1252_1_10873

@[reducible] noncomputable def ec53842_1252_1_10889 :
    Nat :=
  Nat.add ec53842_1252_1_10348 ec53842_1252_1_7759

@[reducible] noncomputable def ec53842_1252_1_10891 :
    Nat :=
  ec53842_1252_1_67 ec53842_1252_1_10881

@[reducible] noncomputable def ec53842_1252_1_10894 :
    Nat :=
  Nat.add ec53842_1252_1_8026 ec53842_1252_1_10304

@[reducible] noncomputable def ec53842_1252_1_10895 :
    Nat :=
  ec53842_1252_1_294 ec53842_1252_1_10889

@[reducible] noncomputable def ec53842_1252_1_10896 :
    Nat :=
  Nat.add ec53842_1252_1_9308 ec53842_1252_1_9766

@[reducible] noncomputable def ec53842_1252_1_10897 :
    Nat :=
  Nat.add ec53842_1252_1_9502 ec53842_1252_1_9500

@[reducible] noncomputable def ec53842_1252_1_10898 :
    Nat :=
  Nat.add ec53842_1252_1_9388 ec53842_1252_1_9651

@[reducible] noncomputable def ec53842_1252_1_10899 :
    Nat :=
  Nat.add ec53842_1252_1_8271 ec53842_1252_1_10264

@[reducible] noncomputable def ec53842_1252_1_10904 :
    Nat :=
  Nat.add ec53842_1252_1_7951 ec53842_1252_1_10362

@[reducible] noncomputable def ec53842_1252_1_10906 :
    Nat :=
  Nat.add ec53842_1252_1_9615 ec53842_1252_1_9454

@[reducible] noncomputable def ec53842_1252_1_10907 :
    Nat :=
  ec53842_1252_1_43 ec53842_1252_1_10899

@[reducible] noncomputable def ec53842_1252_1_10908 :
    Nat :=
  Nat.add ec53842_1252_1_8611 ec53842_1252_1_10195

@[reducible] noncomputable def ec53842_1252_1_10909 :
    Nat :=
  Nat.add ec53842_1252_1_8384 ec53842_1252_1_10263

@[reducible] noncomputable def ec53842_1252_1_10918 :
    Nat :=
  Nat.add ec53842_1252_1_8568 ec53842_1252_1_10238

@[reducible] noncomputable def ec53842_1252_1_10921 :
    Nat :=
  Nat.add ec53842_1252_1_9912 ec53842_1252_1_9264

@[reducible] noncomputable def ec53842_1252_1_10922 :
    Nat :=
  Nat.add ec53842_1252_1_9917 ec53842_1252_1_9269

@[reducible] noncomputable def ec53842_1252_1_10925 :
    Nat :=
  Nat.add ec53842_1252_1_9708 ec53842_1252_1_9472

@[reducible] noncomputable def ec53842_1252_1_10928 :
    Nat :=
  Nat.add ec53842_1252_1_7996 ec53842_1252_1_10413

@[reducible] noncomputable def ec53842_1252_1_10930 :
    Nat :=
  Nat.add ec53842_1252_1_8906 ec53842_1252_1_10145

@[reducible] noncomputable def ec53842_1252_1_10933 :
    Nat :=
  Nat.add ec53842_1252_1_8076 ec53842_1252_1_10405

@[reducible] noncomputable def ec53842_1252_1_10936 :
    Nat :=
  Nat.add ec53842_1252_1_10329 ec53842_1252_1_8341

@[reducible] noncomputable def ec53842_1252_1_10937 :
    Nat :=
  Nat.add ec53842_1252_1_8832 ec53842_1252_1_10206

@[reducible] noncomputable def ec53842_1252_1_10938 :
    Nat :=
  ec53842_1252_1_45 ec53842_1252_1_10925

@[reducible] noncomputable def ec53842_1252_1_10941 :
    Nat :=
  Nat.add ec53842_1252_1_8417 ec53842_1252_1_10335

@[reducible] noncomputable def ec53842_1252_1_10943 :
    Nat :=
  ec53842_1252_1_251 ec53842_1252_1_10933

@[reducible] noncomputable def ec53842_1252_1_10944 :
    Nat :=
  ec53842_1252_1_185 ec53842_1252_1_10936

@[reducible] noncomputable def ec53842_1252_1_10945 :
    Nat :=
  Nat.add ec53842_1252_1_10262 ec53842_1252_1_8686

@[reducible] noncomputable def ec53842_1252_1_10946 :
    Nat :=
  Nat.add ec53842_1252_1_9856 ec53842_1252_1_9419

@[reducible] noncomputable def ec53842_1252_1_10947 :
    Nat :=
  ec53842_1252_1_154 ec53842_1252_1_10941

@[reducible] noncomputable def ec53842_1252_1_10948 :
    Nat :=
  Nat.add ec53842_1252_1_10178 ec53842_1252_1_8959

@[reducible] noncomputable def ec53842_1252_1_10949 :
    Nat :=
  Nat.add ec53842_1252_1_9937 ec53842_1252_1_9370

@[reducible] noncomputable def ec53842_1252_1_10952 :
    Nat :=
  Nat.add ec53842_1252_1_7287 ec53842_1252_1_10575

@[reducible] noncomputable def ec53842_1252_1_10954 :
    Nat :=
  ec53842_1252_1_185 ec53842_1252_1_10945

@[reducible] noncomputable def ec53842_1252_1_10955 :
    Nat :=
  Nat.add ec53842_1252_1_8480 ec53842_1252_1_10358

@[reducible] noncomputable def ec53842_1252_1_10957 :
    Nat :=
  Nat.add ec53842_1252_1_9884 ec53842_1252_1_9452

@[reducible] noncomputable def ec53842_1252_1_10958 :
    Nat :=
  Nat.add ec53842_1252_1_7626 ec53842_1252_1_10544

@[reducible] noncomputable def ec53842_1252_1_10959 :
    Nat :=
  Nat.add ec53842_1252_1_9861 ec53842_1252_1_9475

@[reducible] noncomputable def ec53842_1252_1_10960 :
    Nat :=
  Nat.add ec53842_1252_1_9890 ec53842_1252_1_9447

@[reducible] noncomputable def ec53842_1252_1_10963 :
    Nat :=
  Nat.add ec53842_1252_1_8160 ec53842_1252_1_10473

@[reducible] noncomputable def ec53842_1252_1_10965 :
    Nat :=
  Nat.add ec53842_1252_1_9295 ec53842_1252_1_10032

@[reducible] noncomputable def ec53842_1252_1_10966 :
    Nat :=
  Nat.add ec53842_1252_1_9542 ec53842_1252_1_9828

@[reducible] noncomputable def ec53842_1252_1_10967 :
    Nat :=
  Nat.add ec53842_1252_1_8703 ec53842_1252_1_10320

@[reducible] noncomputable def ec53842_1252_1_10968 :
    Nat :=
  ec53842_1252_1_251 ec53842_1252_1_10958

@[reducible] noncomputable def ec53842_1252_1_10970 :
    Nat :=
  Nat.add ec53842_1252_1_8430 ec53842_1252_1_10423

@[reducible] noncomputable def ec53842_1252_1_10973 :
    Nat :=
  Nat.add ec53842_1252_1_10403 ec53842_1252_1_8503

@[reducible] noncomputable def ec53842_1252_1_10976 :
    Nat :=
  Nat.add ec53842_1252_1_8529 ec53842_1252_1_10388

@[reducible] noncomputable def ec53842_1252_1_10977 :
    Nat :=
  ec53842_1252_1_185 ec53842_1252_1_10963

@[reducible] noncomputable def ec53842_1252_1_10979 :
    Nat :=
  Nat.add ec53842_1252_1_10268 ec53842_1252_1_8944

@[reducible] noncomputable def ec53842_1252_1_10980 :
    Nat :=
  Nat.add ec53842_1252_1_8866 ec53842_1252_1_10288

@[reducible] noncomputable def ec53842_1252_1_10984 :
    Nat :=
  ec53842_1252_1_251 ec53842_1252_1_10973

@[reducible] noncomputable def ec53842_1252_1_10985 :
    Nat :=
  ec53842_1252_1_251 ec53842_1252_1_10970

@[reducible] noncomputable def ec53842_1252_1_10986 :
    Nat :=
  Nat.add ec53842_1252_1_9690 ec53842_1252_1_9796

@[reducible] noncomputable def ec53842_1252_1_10987 :
    Nat :=
  Nat.add ec53842_1252_1_9695 ec53842_1252_1_9795

@[reducible] noncomputable def ec53842_1252_1_10989 :
    Nat :=
  ec53842_1252_1_206 ec53842_1252_1_10980

@[reducible] noncomputable def ec53842_1252_1_10990 :
    Nat :=
  Nat.add ec53842_1252_1_8458 ec53842_1252_1_10458

@[reducible] noncomputable def ec53842_1252_1_10995 :
    Nat :=
  Nat.add ec53842_1252_1_9508 ec53842_1252_1_9985

@[reducible] noncomputable def ec53842_1252_1_10997 :
    Nat :=
  Nat.add ec53842_1252_1_8908 ec53842_1252_1_10330

@[reducible] noncomputable def ec53842_1252_1_11001 :
    Nat :=
  Nat.add ec53842_1252_1_9171 ec53842_1252_1_10248

@[reducible] noncomputable def ec53842_1252_1_11002 :
    Nat :=
  Nat.add ec53842_1252_1_10532 ec53842_1252_1_8258

@[reducible] noncomputable def ec53842_1252_1_11003 :
    Nat :=
  Nat.add ec53842_1252_1_9150 ec53842_1252_1_10254

@[reducible] noncomputable def ec53842_1252_1_11004 :
    Nat :=
  ec53842_1252_1_154 ec53842_1252_1_10997

@[reducible] noncomputable def ec53842_1252_1_11005 :
    Nat :=
  Nat.add ec53842_1252_1_9026 ec53842_1252_1_10323

@[reducible] noncomputable def ec53842_1252_1_11006 :
    Nat :=
  Nat.add ec53842_1252_1_10357 ec53842_1252_1_8981

@[reducible] noncomputable def ec53842_1252_1_11008 :
    Nat :=
  Nat.add ec53842_1252_1_9048 ec53842_1252_1_10314

@[reducible] noncomputable def ec53842_1252_1_11009 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 3674)) ec53842_1252_1_11001

@[reducible] noncomputable def ec53842_1252_1_11010 :
    Nat :=
  ec53842_1252_1_251 ec53842_1252_1_11002

@[reducible] noncomputable def ec53842_1252_1_11012 :
    Nat :=
  Nat.add ec53842_1252_1_8985 ec53842_1252_1_10355

@[reducible] noncomputable def ec53842_1252_1_11015 :
    Nat :=
  ec53842_1252_1_251 ec53842_1252_1_11006

@[reducible] noncomputable def ec53842_1252_1_11016 :
    Nat :=
  Nat.add ec53842_1252_1_8652 ec53842_1252_1_10481

@[reducible] noncomputable def ec53842_1252_1_11017 :
    Nat :=
  Nat.add ec53842_1252_1_10176 ec53842_1252_1_9386

@[reducible] noncomputable def ec53842_1252_1_11018 :
    Nat :=
  ec53842_1252_1_206 ec53842_1252_1_11008

@[reducible] noncomputable def ec53842_1252_1_11019 :
    Nat :=
  Nat.add ec53842_1252_1_9203 ec53842_1252_1_10279

@[reducible] noncomputable def ec53842_1252_1_11020 :
    Nat :=
  Nat.add ec53842_1252_1_10414 ec53842_1252_1_8953

@[reducible] noncomputable def ec53842_1252_1_11021 :
    Nat :=
  Nat.add ec53842_1252_1_8294 ec53842_1252_1_10571

@[reducible] noncomputable def ec53842_1252_1_11023 :
    Nat :=
  Nat.add ec53842_1252_1_10392 ec53842_1252_1_8991

@[reducible] noncomputable def ec53842_1252_1_11027 :
    Nat :=
  Nat.add ec53842_1252_1_8491 ec53842_1252_1_10551

@[reducible] noncomputable def ec53842_1252_1_11028 :
    Nat :=
  ec53842_1252_1_185 ec53842_1252_1_11021

@[reducible] noncomputable def ec53842_1252_1_11029 :
    Nat :=
  Nat.add ec53842_1252_1_8510 ec53842_1252_1_10548

@[reducible] noncomputable def ec53842_1252_1_11031 :
    Nat :=
  ec53842_1252_1_154 ec53842_1252_1_11027

@[reducible] noncomputable def ec53842_1252_1_11032 :
    Nat :=
  Nat.add ec53842_1252_1_9331 ec53842_1252_1_10287

@[reducible] noncomputable def ec53842_1252_1_11033 :
    Nat :=
  Nat.add ec53842_1252_1_8950 ec53842_1252_1_10463

@[reducible] noncomputable def ec53842_1252_1_11034 :
    Nat :=
  Nat.add ec53842_1252_1_9791 ec53842_1252_1_9981

@[reducible] noncomputable def ec53842_1252_1_11035 :
    Nat :=
  Nat.add ec53842_1252_1_9872 ec53842_1252_1_9922

@[reducible] noncomputable def ec53842_1252_1_11036 :
    Nat :=
  Nat.add ec53842_1252_1_8587 ec53842_1252_1_10550

@[reducible] noncomputable def ec53842_1252_1_11040 :
    Nat :=
  Nat.add ec53842_1252_1_8756 ec53842_1252_1_10527

@[reducible] noncomputable def ec53842_1252_1_11041 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 26306663219199)) ec53842_1252_1_11032

@[reducible] noncomputable def ec53842_1252_1_11042 :
    Nat :=
  ec53842_1252_1_206 ec53842_1252_1_11036

@[reducible] noncomputable def ec53842_1252_1_11044 :
    Nat :=
  ec53842_1252_1_151 ec53842_1252_1_11040

@[reducible] noncomputable def ec53842_1252_1_11048 :
    Nat :=
  Nat.add ec53842_1252_1_8999 ec53842_1252_1_10487

@[reducible] noncomputable def ec53842_1252_1_11049 :
    Nat :=
  Nat.add ec53842_1252_1_9908 ec53842_1252_1_9969

@[reducible] noncomputable def ec53842_1252_1_11050 :
    Nat :=
  Nat.add ec53842_1252_1_8819 ec53842_1252_1_10552

@[reducible] noncomputable def ec53842_1252_1_11051 :
    Nat :=
  Nat.add ec53842_1252_1_9218 ec53842_1252_1_10415

@[reducible] noncomputable def ec53842_1252_1_11052 :
    Nat :=
  Nat.add ec53842_1252_1_10375 ec53842_1252_1_9312

@[reducible] noncomputable def ec53842_1252_1_11053 :
    Nat :=
  Nat.add ec53842_1252_1_9418 ec53842_1252_1_10297

@[reducible] noncomputable def ec53842_1252_1_11056 :
    Nat :=
  Nat.add ec53842_1252_1_9151 ec53842_1252_1_10451

@[reducible] noncomputable def ec53842_1252_1_11057 :
    Nat :=
  ec53842_1252_1_45 ec53842_1252_1_11048

@[reducible] noncomputable def ec53842_1252_1_11058 :
    Nat :=
  Nat.add ec53842_1252_1_9219 ec53842_1252_1_10419

@[reducible] noncomputable def ec53842_1252_1_11059 :
    Nat :=
  Nat.add ec53842_1252_1_9583 ec53842_1252_1_10240

@[reducible] noncomputable def ec53842_1252_1_11060 :
    Nat :=
  Nat.add ec53842_1252_1_10754 ec53842_1252_1_7878

@[reducible] noncomputable def ec53842_1252_1_11064 :
    Nat :=
  Nat.add ec53842_1252_1_10672 ec53842_1252_1_8327

@[reducible] noncomputable def ec53842_1252_1_11066 :
    Nat :=
  Nat.add ec53842_1252_1_9960 ec53842_1252_1_9972

@[reducible] noncomputable def ec53842_1252_1_11067 :
    Nat :=
  Nat.add ec53842_1252_1_10282 ec53842_1252_1_9477

@[reducible] noncomputable def ec53842_1252_1_11069 :
    Nat :=
  Nat.add ec53842_1252_1_8667 ec53842_1252_1_10590

@[reducible] noncomputable def ec53842_1252_1_11070 :
    Nat :=
  ec53842_1252_1_251 ec53842_1252_1_11050

@[reducible] noncomputable def ec53842_1252_1_11072 :
    Nat :=
  Nat.add ec53842_1252_1_8678 ec53842_1252_1_10598

@[reducible] noncomputable def ec53842_1252_1_11073 :
    Nat :=
  Nat.add ec53842_1252_1_8966 ec53842_1252_1_10539

@[reducible] noncomputable def ec53842_1252_1_11074 :
    Nat :=
  Nat.add ec53842_1252_1_9153 ec53842_1252_1_10475

@[reducible] noncomputable def ec53842_1252_1_11075 :
    Nat :=
  Nat.add ec53842_1252_1_9290 ec53842_1252_1_10417

@[reducible] noncomputable def ec53842_1252_1_11077 :
    Nat :=
  ec53842_1252_1_251 ec53842_1252_1_11064

@[reducible] noncomputable def ec53842_1252_1_11079 :
    Nat :=
  Nat.add ec53842_1252_1_10510 ec53842_1252_1_9106

@[reducible] noncomputable def ec53842_1252_1_11081 :
    Nat :=
  Nat.add ec53842_1252_1_10312 ec53842_1252_1_9490

@[reducible] noncomputable def ec53842_1252_1_11083 :
    Nat :=
  ec53842_1252_1_67 ec53842_1252_1_11075

@[reducible] noncomputable def ec53842_1252_1_11084 :
    Nat :=
  ec53842_1252_1_154 ec53842_1252_1_11074

@[reducible] noncomputable def ec53842_1252_1_11086 :
    Nat :=
  Nat.add ec53842_1252_1_10328 ec53842_1252_1_9499

@[reducible] noncomputable def ec53842_1252_1_11089 :
    Nat :=
  Nat.add ec53842_1252_1_8889 ec53842_1252_1_10586

@[reducible] noncomputable def ec53842_1252_1_11090 :
    Nat :=
  Nat.add ec53842_1252_1_9540 ec53842_1252_1_10321

@[reducible] noncomputable def ec53842_1252_1_11091 :
    Nat :=
  Nat.add ec53842_1252_1_9299 ec53842_1252_1_10464

@[reducible] noncomputable def ec53842_1252_1_11093 :
    Nat :=
  Nat.add ec53842_1252_1_9815 ec53842_1252_1_10208

@[reducible] noncomputable def ec53842_1252_1_11095 :
    Nat :=
  Nat.add ec53842_1252_1_9260 ec53842_1252_1_10497

@[reducible] noncomputable def ec53842_1252_1_11096 :
    Nat :=
  Nat.add ec53842_1252_1_8313 ec53842_1252_1_10746

@[reducible] noncomputable def ec53842_1252_1_11097 :
    Nat :=
  ec53842_1252_1_45 ec53842_1252_1_11089

@[reducible] noncomputable def ec53842_1252_1_11099 :
    Nat :=
  Nat.add ec53842_1252_1_10549 ec53842_1252_1_9142

@[reducible] noncomputable def ec53842_1252_1_11100 :
    Nat :=
  ec53842_1252_1_45 ec53842_1252_1_11099

@[reducible] noncomputable def ec53842_1252_1_11105 :
    Nat :=
  Nat.add ec53842_1252_1_8942 ec53842_1252_1_10643

@[reducible] noncomputable def ec53842_1252_1_11106 :
    Nat :=
  Nat.add ec53842_1252_1_9650 ec53842_1252_1_10359

@[reducible] noncomputable def ec53842_1252_1_11108 :
    Nat :=
  Nat.add ec53842_1252_1_9763 ec53842_1252_1_10298

@[reducible] noncomputable def ec53842_1252_1_11109 :
    Nat :=
  Nat.add ec53842_1252_1_8911 ec53842_1252_1_10657

@[reducible] noncomputable def ec53842_1252_1_11110 :
    Nat :=
  Nat.add ec53842_1252_1_10318 ec53842_1252_1_9761

@[reducible] noncomputable def ec53842_1252_1_11111 :
    Nat :=
  Nat.add ec53842_1252_1_10340 ec53842_1252_1_9740

@[reducible] noncomputable def ec53842_1252_1_11112 :
    Nat :=
  ec53842_1252_1_206 ec53842_1252_1_11109

@[reducible] noncomputable def ec53842_1252_1_11113 :
    Nat :=
  Nat.add ec53842_1252_1_9614 ec53842_1252_1_10397

@[reducible] noncomputable def ec53842_1252_1_11114 :
    Nat :=
  Nat.add ec53842_1252_1_9987 ec53842_1252_1_10203

@[reducible] noncomputable def ec53842_1252_1_11116 :
    Nat :=
  Nat.add ec53842_1252_1_9669 ec53842_1252_1_10407

@[reducible] noncomputable def ec53842_1252_1_11117 :
    Nat :=
  Nat.add ec53842_1252_1_9677 ec53842_1252_1_10395

@[reducible] noncomputable def ec53842_1252_1_11119 :
    Nat :=
  Nat.add ec53842_1252_1_10692 ec53842_1252_1_8983

@[reducible] noncomputable def ec53842_1252_1_11120 :
    Nat :=
  Nat.add ec53842_1252_1_10338 ec53842_1252_1_9830

@[reducible] noncomputable def ec53842_1252_1_11121 :
    Nat :=
  Nat.add ec53842_1252_1_9612 ec53842_1252_1_10442

@[reducible] noncomputable def ec53842_1252_1_11122 :
    Nat :=
  Nat.add ec53842_1252_1_8904 ec53842_1252_1_10722

@[reducible] noncomputable def ec53842_1252_1_11123 :
    Nat :=
  Nat.add ec53842_1252_1_9645 ec53842_1252_1_10435

@[reducible] noncomputable def ec53842_1252_1_11124 :
    Nat :=
  Nat.add ec53842_1252_1_10579 ec53842_1252_1_9315

@[reducible] noncomputable def ec53842_1252_1_11125 :
    Nat :=
  Nat.add ec53842_1252_1_9582 ec53842_1252_1_10477

@[reducible] noncomputable def ec53842_1252_1_11126 :
    Nat :=
  ec53842_1252_1_295 ec53842_1252_1_11124

@[reducible] noncomputable def ec53842_1252_1_11127 :
    Nat :=
  Nat.add ec53842_1252_1_10023 ec53842_1252_1_10257

@[reducible] noncomputable def ec53842_1252_1_11129 :
    Nat :=
  Nat.add ec53842_1252_1_9332 ec53842_1252_1_10622

@[reducible] noncomputable def ec53842_1252_1_11130 :
    Nat :=
  Nat.add ec53842_1252_1_9613 ec53842_1252_1_10513

@[reducible] noncomputable def ec53842_1252_1_11131 :
    Nat :=
  Nat.add ec53842_1252_1_10718 ec53842_1252_1_9066

@[reducible] noncomputable def ec53842_1252_1_11132 :
    Nat :=
  Nat.add ec53842_1252_1_10650 ec53842_1252_1_9305

@[reducible] noncomputable def ec53842_1252_1_11134 :
    Nat :=
  Nat.add ec53842_1252_1_9123 ec53842_1252_1_10721

@[reducible] noncomputable def ec53842_1252_1_11135 :
    Nat :=
  Nat.add ec53842_1252_1_10402 ec53842_1252_1_9911

@[reducible] noncomputable def ec53842_1252_1_11136 :
    Nat :=
  Nat.add ec53842_1252_1_9256 ec53842_1252_1_10682

@[reducible] noncomputable def ec53842_1252_1_11137 :
    Nat :=
  Nat.add ec53842_1252_1_9935 ec53842_1252_1_10391

@[reducible] noncomputable def ec53842_1252_1_11138 :
    Nat :=
  Nat.add ec53842_1252_1_9794 ec53842_1252_1_10480

@[reducible] noncomputable def ec53842_1252_1_11141 :
    Nat :=
  ec53842_1252_1_206 ec53842_1252_1_11134

@[reducible] noncomputable def ec53842_1252_1_11142 :
    Nat :=
  Nat.add ec53842_1252_1_10445 ec53842_1252_1_9885

@[reducible] noncomputable def ec53842_1252_1_11143 :
    Nat :=
  Nat.add ec53842_1252_1_10557 ec53842_1252_1_9607

@[reducible] noncomputable def ec53842_1252_1_11146 :
    Nat :=
  Nat.add ec53842_1252_1_10667 ec53842_1252_1_9396

@[reducible] noncomputable def ec53842_1252_1_11148 :
    Nat :=
  Nat.add ec53842_1252_1_10054 ec53842_1252_1_10360

@[reducible] noncomputable def ec53842_1252_1_11149 :
    Nat :=
  Nat.add ec53842_1252_1_10202 ec53842_1252_1_10253

@[reducible] noncomputable def ec53842_1252_1_11150 :
    Nat :=
  Nat.add ec53842_1252_1_9501 ec53842_1252_1_10616

@[reducible] noncomputable def ec53842_1252_1_11151 :
    Nat :=
  Nat.add ec53842_1252_1_10367 ec53842_1252_1_10052

@[reducible] noncomputable def ec53842_1252_1_11152 :
    Nat :=
  Nat.add ec53842_1252_1_9371 ec53842_1252_1_10702

@[reducible] noncomputable def ec53842_1252_1_11153 :
    Nat :=
  Nat.add ec53842_1252_1_9494 ec53842_1252_1_10644

@[reducible] noncomputable def ec53842_1252_1_11156 :
    Nat :=
  Nat.add ec53842_1252_1_10149 ec53842_1252_1_10332

@[reducible] noncomputable def ec53842_1252_1_11157 :
    Nat :=
  Nat.add ec53842_1252_1_10154 ec53842_1252_1_10333

@[reducible] noncomputable def ec53842_1252_1_11158 :
    Nat :=
  Nat.add ec53842_1252_1_10053 ec53842_1252_1_10412

@[reducible] noncomputable def ec53842_1252_1_11159 :
    Nat :=
  Nat.add ec53842_1252_1_10185 ec53842_1252_1_10324

@[reducible] noncomputable def ec53842_1252_1_11160 :
    Nat :=
  Nat.add ec53842_1252_1_9334 ec53842_1252_1_10745

@[reducible] noncomputable def ec53842_1252_1_11161 :
    Nat :=
  Nat.add ec53842_1252_1_9336 ec53842_1252_1_10748

@[reducible] noncomputable def ec53842_1252_1_11162 :
    Nat :=
  Nat.add ec53842_1252_1_8741 ec53842_1252_1_10859

@[reducible] noncomputable def ec53842_1252_1_11163 :
    Nat :=
  Nat.add ec53842_1252_1_10022 ec53842_1252_1_10444

@[reducible] noncomputable def ec53842_1252_1_11164 :
    Nat :=
  Nat.add ec53842_1252_1_10285 ec53842_1252_1_10239

@[reducible] noncomputable def ec53842_1252_1_11165 :
    Nat :=
  Nat.add ec53842_1252_1_10728 ec53842_1252_1_9392

@[reducible] noncomputable def ec53842_1252_1_11166 :
    Nat :=
  Nat.add ec53842_1252_1_10635 ec53842_1252_1_9653

@[reducible] noncomputable def ec53842_1252_1_11167 :
    Nat :=
  Nat.add ec53842_1252_1_10459 ec53842_1252_1_10030

@[reducible] noncomputable def ec53842_1252_1_11168 :
    Nat :=
  Nat.add ec53842_1252_1_10681 ec53842_1252_1_9578

@[reducible] noncomputable def ec53842_1252_1_11169 :
    Nat :=
  Nat.add ec53842_1252_1_10411 ec53842_1252_1_10123

@[reducible] noncomputable def ec53842_1252_1_11170 :
    Nat :=
  Nat.add ec53842_1252_1_9304 ec53842_1252_1_10774

@[reducible] noncomputable def ec53842_1252_1_11171 :
    Nat :=
  Nat.add ec53842_1252_1_10633 ec53842_1252_1_9736

@[reducible] noncomputable def ec53842_1252_1_11172 :
    Nat :=
  Nat.add ec53842_1252_1_10703 ec53842_1252_1_9541

@[reducible] noncomputable def ec53842_1252_1_11173 :
    Nat :=
  Nat.add ec53842_1252_1_10151 ec53842_1252_1_10416

@[reducible] noncomputable def ec53842_1252_1_11176 :
    Nat :=
  Nat.add ec53842_1252_1_10325 ec53842_1252_1_10273

@[reducible] noncomputable def ec53842_1252_1_11178 :
    Nat :=
  Nat.add ec53842_1252_1_9956 ec53842_1252_1_10566

@[reducible] noncomputable def ec53842_1252_1_11181 :
    Nat :=
  Nat.add ec53842_1252_1_10507 ec53842_1252_1_10100

@[reducible] noncomputable def ec53842_1252_1_11182 :
    Nat :=
  Nat.add ec53842_1252_1_10624 ec53842_1252_1_9863

@[reducible] noncomputable def ec53842_1252_1_11185 :
    Nat :=
  Nat.add ec53842_1252_1_10331 ec53842_1252_1_10336

@[reducible] noncomputable def ec53842_1252_1_11186 :
    Nat :=
  Nat.add ec53842_1252_1_9769 ec53842_1252_1_10697

@[reducible] noncomputable def ec53842_1252_1_11187 :
    Nat :=
  Nat.add ec53842_1252_1_9691 ec53842_1252_1_10725

@[reducible] noncomputable def ec53842_1252_1_11188 :
    Nat :=
  Nat.add ec53842_1252_1_9699 ec53842_1252_1_10723

@[reducible] noncomputable def ec53842_1252_1_11190 :
    Nat :=
  Nat.add ec53842_1252_1_10614 ec53842_1252_1_9944

@[reducible] noncomputable def ec53842_1252_1_11191 :
    Nat :=
  Nat.add ec53842_1252_1_10302 ec53842_1252_1_10380

@[reducible] noncomputable def ec53842_1252_1_11192 :
    Nat :=
  Nat.add ec53842_1252_1_10493 ec53842_1252_1_10204

@[reducible] noncomputable def ec53842_1252_1_11196 :
    Nat :=
  Nat.add ec53842_1252_1_10319 ec53842_1252_1_10393

@[reducible] noncomputable def ec53842_1252_1_11198 :
    Nat :=
  Nat.add ec53842_1252_1_10600 ec53842_1252_1_10031

@[reducible] noncomputable def ec53842_1252_1_11199 :
    Nat :=
  Nat.add ec53842_1252_1_10118 ec53842_1252_1_10563

@[reducible] noncomputable def ec53842_1252_1_11201 :
    Nat :=
  Nat.add ec53842_1252_1_9792 ec53842_1252_1_10734

@[reducible] noncomputable def ec53842_1252_1_11203 :
    Nat :=
  Nat.add ec53842_1252_1_10232 ec53842_1252_1_10516

@[reducible] noncomputable def ec53842_1252_1_11205 :
    Nat :=
  Nat.add ec53842_1252_1_10715 ec53842_1252_1_9914

@[reducible] noncomputable def ec53842_1252_1_11206 :
    Nat :=
  Nat.add ec53842_1252_1_10293 ec53842_1252_1_10489

@[reducible] noncomputable def ec53842_1252_1_11207 :
    Nat :=
  Nat.add ec53842_1252_1_10478 ec53842_1252_1_10300

@[reducible] noncomputable def ec53842_1252_1_11208 :
    Nat :=
  Nat.add ec53842_1252_1_10110 ec53842_1252_1_10603

@[reducible] noncomputable def ec53842_1252_1_11210 :
    Nat :=
  Nat.add ec53842_1252_1_10296 ec53842_1252_1_10501

@[reducible] noncomputable def ec53842_1252_1_11211 :
    Nat :=
  Nat.add ec53842_1252_1_9259 ec53842_1252_1_10898

@[reducible] noncomputable def ec53842_1252_1_11212 :
    Nat :=
  Nat.add ec53842_1252_1_9421 ec53842_1252_1_10864

@[reducible] noncomputable def ec53842_1252_1_11213 :
    Nat :=
  Nat.add ec53842_1252_1_10654 ec53842_1252_1_10083

@[reducible] noncomputable def ec53842_1252_1_11216 :
    Nat :=
  Nat.add ec53842_1252_1_10198 ec53842_1252_1_10602

@[reducible] noncomputable def ec53842_1252_1_11217 :
    Nat :=
  Nat.add ec53842_1252_1_10211 ec53842_1252_1_10601

@[reducible] noncomputable def ec53842_1252_1_11218 :
    Nat :=
  Nat.add ec53842_1252_1_10059 ec53842_1252_1_10691

@[reducible] noncomputable def ec53842_1252_1_11219 :
    Nat :=
  Nat.add ec53842_1252_1_10628 ec53842_1252_1_10194

@[reducible] noncomputable def ec53842_1252_1_11220 :
    Nat :=
  Nat.add ec53842_1252_1_10146 ec53842_1252_1_10663

@[reducible] noncomputable def ec53842_1252_1_11221 :
    Nat :=
  Nat.add ec53842_1252_1_10430 ec53842_1252_1_10460

@[reducible] noncomputable def ec53842_1252_1_11222 :
    Nat :=
  Nat.add ec53842_1252_1_10057 ec53842_1252_1_10730

@[reducible] noncomputable def ec53842_1252_1_11223 :
    Nat :=
  Nat.add ec53842_1252_1_10199 ec53842_1252_1_10648

@[reducible] noncomputable def ec53842_1252_1_11224 :
    Nat :=
  Nat.add ec53842_1252_1_9772 ec53842_1252_1_10830

@[reducible] noncomputable def ec53842_1252_1_11225 :
    Nat :=
  Nat.add ec53842_1252_1_9928 ec53842_1252_1_10782

@[reducible] noncomputable def ec53842_1252_1_11226 :
    Nat :=
  Nat.add ec53842_1252_1_10377 ec53842_1252_1_10535

@[reducible] noncomputable def ec53842_1252_1_11227 :
    Nat :=
  Nat.add ec53842_1252_1_10519 ec53842_1252_1_10394

@[reducible] noncomputable def ec53842_1252_1_11228 :
    Nat :=
  Nat.add ec53842_1252_1_10425 ec53842_1252_1_10491

@[reducible] noncomputable def ec53842_1252_1_11229 :
    Nat :=
  Nat.add ec53842_1252_1_10719 ec53842_1252_1_10107

@[reducible] noncomputable def ec53842_1252_1_11230 :
    Nat :=
  Nat.add ec53842_1252_1_10017 ec53842_1252_1_10757

@[reducible] noncomputable def ec53842_1252_1_11231 :
    Nat :=
  Nat.add ec53842_1252_1_10619 ec53842_1252_1_10272

@[reducible] noncomputable def ec53842_1252_1_11233 :
    Nat :=
  Nat.add ec53842_1252_1_10428 ec53842_1252_1_10512

@[reducible] noncomputable def ec53842_1252_1_11234 :
    Nat :=
  Nat.add ec53842_1252_1_10066 ec53842_1252_1_10758

@[reducible] noncomputable def ec53842_1252_1_11236 :
    Nat :=
  Nat.add ec53842_1252_1_10547 ec53842_1252_1_10431

@[reducible] noncomputable def ec53842_1252_1_11237 :
    Nat :=
  Nat.add ec53842_1252_1_10346 ec53842_1252_1_10612

@[reducible] noncomputable def ec53842_1252_1_11241 :
    Nat :=
  Nat.add ec53842_1252_1_10241 ec53842_1252_1_10731

@[reducible] noncomputable def ec53842_1252_1_11242 :
    Nat :=
  Nat.add ec53842_1252_1_10128 ec53842_1252_1_10770

@[reducible] noncomputable def ec53842_1252_1_11244 :
    Nat :=
  Nat.add ec53842_1252_1_10664 ec53842_1252_1_10342

@[reducible] noncomputable def ec53842_1252_1_11245 :
    Nat :=
  Nat.add ec53842_1252_1_10521 ec53842_1252_1_10520

@[reducible] noncomputable def ec53842_1252_1_11247 :
    Nat :=
  Nat.add ec53842_1252_1_10255 ec53842_1252_1_10743

@[reducible] noncomputable def ec53842_1252_1_11248 :
    Nat :=
  Nat.add ec53842_1252_1_10429 ec53842_1252_1_10607

@[reducible] noncomputable def ec53842_1252_1_11250 :
    Nat :=
  Nat.add ec53842_1252_1_10372 ec53842_1252_1_10662

@[reducible] noncomputable def ec53842_1252_1_11251 :
    Nat :=
  Nat.add ec53842_1252_1_10509 ec53842_1252_1_10568

@[reducible] noncomputable def ec53842_1252_1_11253 :
    Nat :=
  Nat.add ec53842_1252_1_10437 ec53842_1252_1_10660

@[reducible] noncomputable def ec53842_1252_1_11254 :
    Nat :=
  Nat.add ec53842_1252_1_10112 ec53842_1252_1_10834

@[reducible] noncomputable def ec53842_1252_1_11256 :
    Nat :=
  Nat.add ec53842_1252_1_10409 ec53842_1252_1_10690

@[reducible] noncomputable def ec53842_1252_1_11257 :
    Nat :=
  Nat.add ec53842_1252_1_10623 ec53842_1252_1_10492

@[reducible] noncomputable def ec53842_1252_1_11258 :
    Nat :=
  Nat.add ec53842_1252_1_9389 ec53842_1252_1_11005

@[reducible] noncomputable def ec53842_1252_1_11259 :
    Nat :=
  Nat.add ec53842_1252_1_10573 ec53842_1252_1_10553

@[reducible] noncomputable def ec53842_1252_1_11261 :
    Nat :=
  Nat.add ec53842_1252_1_10638 ec53842_1252_1_10503

@[reducible] noncomputable def ec53842_1252_1_11263 :
    Nat :=
  Nat.add ec53842_1252_1_9262 ec53842_1252_1_11034

@[reducible] noncomputable def ec53842_1252_1_11264 :
    Nat :=
  Nat.add ec53842_1252_1_10313 ec53842_1252_1_10776

@[reducible] noncomputable def ec53842_1252_1_11265 :
    Nat :=
  Nat.add ec53842_1252_1_10537 ec53842_1252_1_10652

@[reducible] noncomputable def ec53842_1252_1_11266 :
    Nat :=
  Nat.add ec53842_1252_1_10479 ec53842_1252_1_10704

@[reducible] noncomputable def ec53842_1252_1_11270 :
    Nat :=
  Nat.add ec53842_1252_1_9891 ec53842_1252_1_10949

@[reducible] noncomputable def ec53842_1252_1_11271 :
    Nat :=
  Nat.add ec53842_1252_1_10523 ec53842_1252_1_10694

@[reducible] noncomputable def ec53842_1252_1_11272 :
    Nat :=
  Nat.add ec53842_1252_1_10048 ec53842_1252_1_10918

@[reducible] noncomputable def ec53842_1252_1_11273 :
    Nat :=
  Nat.add ec53842_1252_1_9428 ec53842_1252_1_11035

@[reducible] noncomputable def ec53842_1252_1_11274 :
    Nat :=
  Nat.add ec53842_1252_1_10775 ec53842_1252_1_10399

@[reducible] noncomputable def ec53842_1252_1_11275 :
    Nat :=
  Nat.add ec53842_1252_1_10820 ec53842_1252_1_10309

@[reducible] noncomputable def ec53842_1252_1_11276 :
    Nat :=
  Nat.add ec53842_1252_1_9980 ec53842_1252_1_10940

@[reducible] noncomputable def ec53842_1252_1_11277 :
    Nat :=
  Nat.add ec53842_1252_1_10495 ec53842_1252_1_10753

@[reducible] noncomputable def ec53842_1252_1_11278 :
    Nat :=
  Nat.add ec53842_1252_1_10267 ec53842_1252_1_10853

@[reducible] noncomputable def ec53842_1252_1_11280 :
    Nat :=
  Nat.add ec53842_1252_1_10707 ec53842_1252_1_10559

@[reducible] noncomputable def ec53842_1252_1_11281 :
    Nat :=
  Nat.add ec53842_1252_1_10546 ec53842_1252_1_10720

@[reducible] noncomputable def ec53842_1252_1_11282 :
    Nat :=
  Nat.add ec53842_1252_1_10620 ec53842_1252_1_10649

@[reducible] noncomputable def ec53842_1252_1_11283 :
    Nat :=
  Nat.add ec53842_1252_1_10560 ec53842_1252_1_10717

@[reducible] noncomputable def ec53842_1252_1_11284 :
    Nat :=
  Nat.add ec53842_1252_1_10666 ec53842_1252_1_10615

@[reducible] noncomputable def ec53842_1252_1_11285 :
    Nat :=
  Nat.add ec53842_1252_1_10271 ec53842_1252_1_10890

@[reducible] noncomputable def ec53842_1252_1_11292 :
    Nat :=
  Nat.add ec53842_1252_1_10577 ec53842_1252_1_10740

@[reducible] noncomputable def ec53842_1252_1_11296 :
    Nat :=
  Nat.add ec53842_1252_1_10966 ec53842_1252_1_10090

@[reducible] noncomputable def ec53842_1252_1_11297 :
    Nat :=
  Nat.add ec53842_1252_1_10482 ec53842_1252_1_10811

@[reducible] noncomputable def ec53842_1252_1_11299 :
    Nat :=
  Nat.add ec53842_1252_1_10389 ec53842_1252_1_10858

@[reducible] noncomputable def ec53842_1252_1_11300 :
    Nat :=
  Nat.add ec53842_1252_1_9268 ec53842_1252_1_11111

@[reducible] noncomputable def ec53842_1252_1_11301 :
    Nat :=
  Nat.add ec53842_1252_1_10538 ec53842_1252_1_10787

@[reducible] noncomputable def ec53842_1252_1_11303 :
    Nat :=
  Nat.add ec53842_1252_1_10334 ec53842_1252_1_10894

@[reducible] noncomputable def ec53842_1252_1_11304 :
    Nat :=
  Nat.add ec53842_1252_1_10985 ec53842_1252_1_10079

@[reducible] noncomputable def ec53842_1252_1_11305 :
    Nat :=
  Nat.add ec53842_1252_1_10522 ec53842_1252_1_10803

@[reducible] noncomputable def ec53842_1252_1_11307 :
    Nat :=
  Nat.add ec53842_1252_1_10483 ec53842_1252_1_10839

@[reducible] noncomputable def ec53842_1252_1_11313 :
    Nat :=
  Nat.add ec53842_1252_1_10439 ec53842_1252_1_10901

@[reducible] noncomputable def ec53842_1252_1_11314 :
    Nat :=
  Nat.add ec53842_1252_1_10826 ec53842_1252_1_10576

@[reducible] noncomputable def ec53842_1252_1_11315 :
    Nat :=
  Nat.add ec53842_1252_1_10443 ec53842_1252_1_10907

@[reducible] noncomputable def ec53842_1252_1_11316 :
    Nat :=
  Nat.add ec53842_1252_1_10891 ec53842_1252_1_10496

@[reducible] noncomputable def ec53842_1252_1_11317 :
    Nat :=
  Nat.add ec53842_1252_1_10256 ec53842_1252_1_10986

@[reducible] noncomputable def ec53842_1252_1_11319 :
    Nat :=
  Nat.add ec53842_1252_1_10954 ec53842_1252_1_10341

@[reducible] noncomputable def ec53842_1252_1_11320 :
    Nat :=
  Nat.add ec53842_1252_1_10982 ec53842_1252_1_10270

@[reducible] noncomputable def ec53842_1252_1_11321 :
    Nat :=
  Nat.add ec53842_1252_1_10494 ec53842_1252_1_10895

@[reducible] noncomputable def ec53842_1252_1_11322 :
    Nat :=
  Nat.add ec53842_1252_1_10525 ec53842_1252_1_10884

@[reducible] noncomputable def ec53842_1252_1_11323 :
    Nat :=
  Nat.add ec53842_1252_1_10524 ec53842_1252_1_10882

@[reducible] noncomputable def ec53842_1252_1_11325 :
    Nat :=
  Nat.add ec53842_1252_1_10376 ec53842_1252_1_10960

@[reducible] noncomputable def ec53842_1252_1_11326 :
    Nat :=
  Nat.add ec53842_1252_1_10374 ec53842_1252_1_10957

@[reducible] noncomputable def ec53842_1252_1_11327 :
    Nat :=
  Nat.add ec53842_1252_1_9646 ec53842_1252_1_11114

@[reducible] noncomputable def ec53842_1252_1_11328 :
    Nat :=
  Nat.add ec53842_1252_1_10339 ec53842_1252_1_10978

@[reducible] noncomputable def ec53842_1252_1_11329 :
    Nat :=
  Nat.add ec53842_1252_1_10764 ec53842_1252_1_10749

@[reducible] noncomputable def ec53842_1252_1_11330 :
    Nat :=
  Nat.add ec53842_1252_1_10283 ec53842_1252_1_10999

@[reducible] noncomputable def ec53842_1252_1_11331 :
    Nat :=
  Nat.add ec53842_1252_1_10902 ec53842_1252_1_10536

@[reducible] noncomputable def ec53842_1252_1_11332 :
    Nat :=
  Nat.add ec53842_1252_1_10716 ec53842_1252_1_10793

@[reducible] noncomputable def ec53842_1252_1_11333 :
    Nat :=
  Nat.add ec53842_1252_1_10756 ec53842_1252_1_10771

@[reducible] noncomputable def ec53842_1252_1_11336 :
    Nat :=
  Nat.add ec53842_1252_1_10846 ec53842_1252_1_10665

@[reducible] noncomputable def ec53842_1252_1_11338 :
    Nat :=
  Nat.add ec53842_1252_1_10848 ec53842_1252_1_10676

@[reducible] noncomputable def ec53842_1252_1_11339 :
    Nat :=
  Nat.add ec53842_1252_1_10651 ec53842_1252_1_10865

@[reducible] noncomputable def ec53842_1252_1_11340 :
    Nat :=
  Nat.add ec53842_1252_1_10130 ec53842_1252_1_11059

@[reducible] noncomputable def ec53842_1252_1_11341 :
    Nat :=
  Nat.add ec53842_1252_1_10741 ec53842_1252_1_10810

@[reducible] noncomputable def ec53842_1252_1_11342 :
    Nat :=
  Nat.add ec53842_1252_1_10772 ec53842_1252_1_10780

@[reducible] noncomputable def ec53842_1252_1_11343 :
    Nat :=
  Nat.add ec53842_1252_1_10750 ec53842_1252_1_10805

@[reducible] noncomputable def ec53842_1252_1_11345 :
    Nat :=
  Nat.add ec53842_1252_1_11004 ec53842_1252_1_10371

@[reducible] noncomputable def ec53842_1252_1_11346 :
    Nat :=
  Nat.add ec53842_1252_1_10751 ec53842_1252_1_10822

@[reducible] noncomputable def ec53842_1252_1_11347 :
    Nat :=
  Nat.add ec53842_1252_1_10813 ec53842_1252_1_10760

@[reducible] noncomputable def ec53842_1252_1_11348 :
    Nat :=
  Nat.add ec53842_1252_1_10769 ec53842_1252_1_10802

@[reducible] noncomputable def ec53842_1252_1_11349 :
    Nat :=
  Nat.add ec53842_1252_1_10303 ec53842_1252_1_11033

@[reducible] noncomputable def ec53842_1252_1_11350 :
    Nat :=
  Nat.add ec53842_1252_1_10695 ec53842_1252_1_10880

@[reducible] noncomputable def ec53842_1252_1_11351 :
    Nat :=
  Nat.add ec53842_1252_1_10636 ec53842_1252_1_10917

@[reducible] noncomputable def ec53842_1252_1_11352 :
    Nat :=
  Nat.add ec53842_1252_1_10455 ec53842_1252_1_11000

@[reducible] noncomputable def ec53842_1252_1_11353 :
    Nat :=
  Nat.add ec53842_1252_1_9529 ec53842_1252_1_11162

@[reducible] noncomputable def ec53842_1252_1_11354 :
    Nat :=
  Nat.add ec53842_1252_1_11044 ec53842_1252_1_10299

@[reducible] noncomputable def ec53842_1252_1_11355 :
    Nat :=
  Nat.add ec53842_1252_1_11015 ec53842_1252_1_10426

@[reducible] noncomputable def ec53842_1252_1_11356 :
    Nat :=
  Nat.add ec53842_1252_1_9702 ec53842_1252_1_11149

@[reducible] noncomputable def ec53842_1252_1_11359 :
    Nat :=
  Nat.add ec53842_1252_1_9579 ec53842_1252_1_11163

@[reducible] noncomputable def ec53842_1252_1_11360 :
    Nat :=
  Nat.add ec53842_1252_1_10938 ec53842_1252_1_10634

@[reducible] noncomputable def ec53842_1252_1_11361 :
    Nat :=
  Nat.add ec53842_1252_1_10343 ec53842_1252_1_11053

@[reducible] noncomputable def ec53842_1252_1_11362 :
    Nat :=
  Nat.add ec53842_1252_1_10906 ec53842_1252_1_10708

@[reducible] noncomputable def ec53842_1252_1_11363 :
    Nat :=
  Nat.add ec53842_1252_1_9916 ec53842_1252_1_11137

@[reducible] noncomputable def ec53842_1252_1_11364 :
    Nat :=
  Nat.add ec53842_1252_1_9860 ec53842_1252_1_11150

@[reducible] noncomputable def ec53842_1252_1_11365 :
    Nat :=
  Nat.add ec53842_1252_1_10680 ec53842_1252_1_10944

@[reducible] noncomputable def ec53842_1252_1_11366 :
    Nat :=
  Nat.add ec53842_1252_1_10968 ec53842_1252_1_10625

@[reducible] noncomputable def ec53842_1252_1_11367 :
    Nat :=
  Nat.add ec53842_1252_1_10373 ec53842_1252_1_11057

@[reducible] noncomputable def ec53842_1252_1_11368 :
    Nat :=
  Nat.add ec53842_1252_1_10959 ec53842_1252_1_10656

@[reducible] noncomputable def ec53842_1252_1_11369 :
    Nat :=
  Nat.add ec53842_1252_1_10877 ec53842_1252_1_10788

@[reducible] noncomputable def ec53842_1252_1_11371 :
    Nat :=
  Nat.add ec53842_1252_1_10705 ec53842_1252_1_10953

@[reducible] noncomputable def ec53842_1252_1_11373 :
    Nat :=
  Nat.add ec53842_1252_1_10687 ec53842_1252_1_10984

@[reducible] noncomputable def ec53842_1252_1_11374 :
    Nat :=
  Nat.add ec53842_1252_1_9580 ec53842_1252_1_11198

@[reducible] noncomputable def ec53842_1252_1_11375 :
    Nat :=
  Nat.add ec53842_1252_1_10306 ec53842_1252_1_11113

@[reducible] noncomputable def ec53842_1252_1_11376 :
    Nat :=
  Nat.add ec53842_1252_1_10819 ec53842_1252_1_10897

@[reducible] noncomputable def ec53842_1252_1_11377 :
    Nat :=
  Nat.add ec53842_1252_1_10221 ec53842_1252_1_11130

@[reducible] noncomputable def ec53842_1252_1_11378 :
    Nat :=
  Nat.add ec53842_1252_1_10809 ec53842_1252_1_10909

@[reducible] noncomputable def ec53842_1252_1_11380 :
    Nat :=
  Nat.add ec53842_1252_1_9938 ec53842_1252_1_11173

@[reducible] noncomputable def ec53842_1252_1_11381 :
    Nat :=
  Nat.add ec53842_1252_1_9507 ec53842_1252_1_11212

@[reducible] noncomputable def ec53842_1252_1_11382 :
    Nat :=
  Nat.add ec53842_1252_1_10812 ec53842_1252_1_10930

@[reducible] noncomputable def ec53842_1252_1_11383 :
    Nat :=
  Nat.add ec53842_1252_1_9147 ec53842_1252_1_11241

@[reducible] noncomputable def ec53842_1252_1_11384 :
    Nat :=
  Nat.add ec53842_1252_1_10545 ec53842_1252_1_11091

@[reducible] noncomputable def ec53842_1252_1_11385 :
    Nat :=
  Nat.add ec53842_1252_1_10611 ec53842_1252_1_11058

@[reducible] noncomputable def ec53842_1252_1_11387 :
    Nat :=
  Nat.add ec53842_1252_1_10618 ec53842_1252_1_11065

@[reducible] noncomputable def ec53842_1252_1_11388 :
    Nat :=
  Nat.add ec53842_1252_1_10286 ec53842_1252_1_11146

@[reducible] noncomputable def ec53842_1252_1_11389 :
    Nat :=
  Nat.add ec53842_1252_1_11018 ec53842_1252_1_10752

@[reducible] noncomputable def ec53842_1252_1_11391 :
    Nat :=
  Nat.add ec53842_1252_1_10242 ec53842_1252_1_11167

@[reducible] noncomputable def ec53842_1252_1_11392 :
    Nat :=
  Nat.add ec53842_1252_1_10427 ec53842_1252_1_11129

@[reducible] noncomputable def ec53842_1252_1_11393 :
    Nat :=
  Nat.add ec53842_1252_1_10908 ec53842_1252_1_10904

@[reducible] noncomputable def ec53842_1252_1_11394 :
    Nat :=
  Nat.add ec53842_1252_1_10609 ec53842_1252_1_11096

@[reducible] noncomputable def ec53842_1252_1_11395 :
    Nat :=
  Nat.add ec53842_1252_1_10223 ec53842_1252_1_11181

@[reducible] noncomputable def ec53842_1252_1_11397 :
    Nat :=
  Nat.add ec53842_1252_1_10565 ec53842_1252_1_11122

@[reducible] noncomputable def ec53842_1252_1_11398 :
    Nat :=
  Nat.add ec53842_1252_1_10977 ec53842_1252_1_10885

@[reducible] noncomputable def ec53842_1252_1_11399 :
    Nat :=
  Nat.add ec53842_1252_1_10646 ec53842_1252_1_11106

@[reducible] noncomputable def ec53842_1252_1_11400 :
    Nat :=
  Nat.add ec53842_1252_1_10476 ec53842_1252_1_11148

@[reducible] noncomputable def ec53842_1252_1_11401 :
    Nat :=
  Nat.add ec53842_1252_1_10562 ec53842_1252_1_11132

@[reducible] noncomputable def ec53842_1252_1_11402 :
    Nat :=
  Nat.add ec53842_1252_1_10866 ec53842_1252_1_11011

@[reducible] noncomputable def ec53842_1252_1_11404 :
    Nat :=
  Nat.add ec53842_1252_1_10180 ec53842_1252_1_11208

@[reducible] noncomputable def ec53842_1252_1_11405 :
    Nat :=
  Nat.add ec53842_1252_1_10356 ec53842_1252_1_11185

@[reducible] noncomputable def ec53842_1252_1_11406 :
    Nat :=
  Nat.add ec53842_1252_1_10105 ec53842_1252_1_11226

@[reducible] noncomputable def ec53842_1252_1_11407 :
    Nat :=
  Nat.add ec53842_1252_1_10886 ec53842_1252_1_11028

@[reducible] noncomputable def ec53842_1252_1_11408 :
    Nat :=
  Nat.add ec53842_1252_1_10556 ec53842_1252_1_11156

@[reducible] noncomputable def ec53842_1252_1_11409 :
    Nat :=
  Nat.add ec53842_1252_1_10555 ec53842_1252_1_11157

@[reducible] noncomputable def ec53842_1252_1_11410 :
    Nat :=
  Nat.add ec53842_1252_1_11110 ec53842_1252_1_10762

@[reducible] noncomputable def ec53842_1252_1_11411 :
    Nat :=
  Nat.add ec53842_1252_1_10824 ec53842_1252_1_11084

@[reducible] noncomputable def ec53842_1252_1_11412 :
    Nat :=
  Nat.add ec53842_1252_1_10317 ec53842_1252_1_11210

@[reducible] noncomputable def ec53842_1252_1_11413 :
    Nat :=
  Nat.add ec53842_1252_1_10841 ec53842_1252_1_11083

@[reducible] noncomputable def ec53842_1252_1_11415 :
    Nat :=
  Nat.add ec53842_1252_1_10472 ec53842_1252_1_11193

@[reducible] noncomputable def ec53842_1252_1_11416 :
    Nat :=
  Nat.add ec53842_1252_1_10471 ec53842_1252_1_11194

@[reducible] noncomputable def ec53842_1252_1_11417 :
    Nat :=
  Nat.add ec53842_1252_1_10621 ec53842_1252_1_11158

@[reducible] noncomputable def ec53842_1252_1_11418 :
    Nat :=
  Nat.add ec53842_1252_1_10926 ec53842_1252_1_11029

@[reducible] noncomputable def ec53842_1252_1_11419 :
    Nat :=
  Nat.add ec53842_1252_1_10653 ec53842_1252_1_11154

@[reducible] noncomputable def ec53842_1252_1_11420 :
    Nat :=
  Nat.add ec53842_1252_1_10778 ec53842_1252_1_11123

@[reducible] noncomputable def ec53842_1252_1_11421 :
    Nat :=
  Nat.add ec53842_1252_1_10511 ec53842_1252_1_11190

@[reducible] noncomputable def ec53842_1252_1_11422 :
    Nat :=
  Nat.add ec53842_1252_1_10845 ec53842_1252_1_11100

@[reducible] noncomputable def ec53842_1252_1_11423 :
    Nat :=
  Nat.add ec53842_1252_1_10738 ec53842_1252_1_11144

@[reducible] noncomputable def ec53842_1252_1_11424 :
    Nat :=
  Nat.add ec53842_1252_1_10979 ec53842_1252_1_11012

@[reducible] noncomputable def ec53842_1252_1_11425 :
    Nat :=
  Nat.add ec53842_1252_1_10661 ec53842_1252_1_11165

@[reducible] noncomputable def ec53842_1252_1_11426 :
    Nat :=
  Nat.add ec53842_1252_1_10947 ec53842_1252_1_11031

@[reducible] noncomputable def ec53842_1252_1_11427 :
    Nat :=
  Nat.add ec53842_1252_1_10410 ec53842_1252_1_11216

@[reducible] noncomputable def ec53842_1252_1_11428 :
    Nat :=
  Nat.add ec53842_1252_1_10823 ec53842_1252_1_11120

@[reducible] noncomputable def ec53842_1252_1_11429 :
    Nat :=
  Nat.add ec53842_1252_1_10390 ec53842_1252_1_11228

@[reducible] noncomputable def ec53842_1252_1_11430 :
    Nat :=
  Nat.add ec53842_1252_1_11112 ec53842_1252_1_10868

@[reducible] noncomputable def ec53842_1252_1_11431 :
    Nat :=
  Nat.add ec53842_1252_1_10558 ec53842_1252_1_11203

@[reducible] noncomputable def ec53842_1252_1_11432 :
    Nat :=
  Nat.add ec53842_1252_1_10943 ec53842_1252_1_11070

@[reducible] noncomputable def ec53842_1252_1_11433 :
    Nat :=
  Nat.add ec53842_1252_1_10801 ec53842_1252_1_11143

@[reducible] noncomputable def ec53842_1252_1_11434 :
    Nat :=
  Nat.add ec53842_1252_1_11042 ec53842_1252_1_10989

@[reducible] noncomputable def ec53842_1252_1_11435 :
    Nat :=
  Nat.add ec53842_1252_1_10259 ec53842_1252_1_11256

@[reducible] noncomputable def ec53842_1252_1_11436 :
    Nat :=
  Nat.add ec53842_1252_1_10103 ec53842_1252_1_11271

@[reducible] noncomputable def ec53842_1252_1_11437 :
    Nat :=
  Nat.add ec53842_1252_1_10613 ec53842_1252_1_11209

@[reducible] noncomputable def ec53842_1252_1_11438 :
    Nat :=
  Nat.add ec53842_1252_1_11141 ec53842_1252_1_10887

@[reducible] noncomputable def ec53842_1252_1_11439 :
    Nat :=
  Nat.add ec53842_1252_1_11077 ec53842_1252_1_11010

@[reducible] noncomputable def ec53842_1252_1_11440 :
    Nat :=
  Nat.add ec53842_1252_1_9797 ec53842_1252_1_11316

@[reducible] noncomputable def ec53842_1252_1_11442 :
    Nat :=
  Nat.add ec53842_1252_1_10849 ec53842_1252_1_11169

@[reducible] noncomputable def ec53842_1252_1_11443 :
    Nat :=
  Nat.add ec53842_1252_1_10768 ec53842_1252_1_11199

@[reducible] noncomputable def ec53842_1252_1_11444 :
    Nat :=
  Nat.add ec53842_1252_1_10578 ec53842_1252_1_11238

@[reducible] noncomputable def ec53842_1252_1_11445 :
    Nat :=
  Nat.add ec53842_1252_1_11067 ec53842_1252_1_11039

@[reducible] noncomputable def ec53842_1252_1_11446 :
    Nat :=
  Nat.add ec53842_1252_1_10627 ec53842_1252_1_11237

@[reducible] noncomputable def ec53842_1252_1_11447 :
    Nat :=
  Nat.add ec53842_1252_1_11081 ec53842_1252_1_11049

@[reducible] noncomputable def ec53842_1252_1_11448 :
    Nat :=
  Nat.add ec53842_1252_1_11023 ec53842_1252_1_11105

@[reducible] noncomputable def ec53842_1252_1_11449 :
    Nat :=
  Nat.add ec53842_1252_1_11121 ec53842_1252_1_11003

@[reducible] noncomputable def ec53842_1252_1_11450 :
    Nat :=
  Nat.add ec53842_1252_1_10561 ec53842_1252_1_11252

@[reducible] noncomputable def ec53842_1252_1_11451 :
    Nat :=
  Nat.add ec53842_1252_1_11020 ec53842_1252_1_11107

@[reducible] noncomputable def ec53842_1252_1_11452 :
    Nat :=
  Nat.add ec53842_1252_1_10679 ec53842_1252_1_11236

@[reducible] noncomputable def ec53842_1252_1_11453 :
    Nat :=
  Nat.add ec53842_1252_1_10922 ec53842_1252_1_11160

@[reducible] noncomputable def ec53842_1252_1_11454 :
    Nat :=
  Nat.add ec53842_1252_1_10921 ec53842_1252_1_11161

@[reducible] noncomputable def ec53842_1252_1_11455 :
    Nat :=
  Nat.add ec53842_1252_1_10732 ec53842_1252_1_11231

@[reducible] noncomputable def ec53842_1252_1_11456 :
    Nat :=
  Nat.add ec53842_1252_1_11086 ec53842_1252_1_11066

@[reducible] noncomputable def ec53842_1252_1_11459 :
    Nat :=
  Nat.add ec53842_1252_1_10781 ec53842_1252_1_11229

@[reducible] noncomputable def ec53842_1252_1_11460 :
    Nat :=
  Nat.add ec53842_1252_1_10747 ec53842_1252_1_11243

@[reducible] noncomputable def ec53842_1252_1_11461 :
    Nat :=
  Nat.add ec53842_1252_1_11182 ec53842_1252_1_10946

@[reducible] noncomputable def ec53842_1252_1_11462 :
    Nat :=
  Nat.add ec53842_1252_1_10767 ec53842_1252_1_11244

@[reducible] noncomputable def ec53842_1252_1_11463 :
    Nat :=
  Nat.add ec53842_1252_1_10855 ec53842_1252_1_11220

@[reducible] noncomputable def ec53842_1252_1_11464 :
    Nat :=
  Nat.add ec53842_1252_1_10929 ec53842_1252_1_11201

@[reducible] noncomputable def ec53842_1252_1_11465 :
    Nat :=
  Nat.add ec53842_1252_1_10688 ec53842_1252_1_11267

@[reducible] noncomputable def ec53842_1252_1_11467 :
    Nat :=
  Nat.add ec53842_1252_1_11079 ec53842_1252_1_11133

@[reducible] noncomputable def ec53842_1252_1_11468 :
    Nat :=
  Nat.add ec53842_1252_1_11142 ec53842_1252_1_11052

@[reducible] noncomputable def ec53842_1252_1_11469 :
    Nat :=
  Nat.add ec53842_1252_1_10952 ec53842_1252_1_11206

@[reducible] noncomputable def ec53842_1252_1_11470 :
    Nat :=
  Nat.add ec53842_1252_1_10814 ec53842_1252_1_11251

@[reducible] noncomputable def ec53842_1252_1_11471 :
    Nat :=
  Nat.add ec53842_1252_1_10794 ec53842_1252_1_11257

@[reducible] noncomputable def ec53842_1252_1_11472 :
    Nat :=
  Nat.add ec53842_1252_1_10617 ec53842_1252_1_11302

@[reducible] noncomputable def ec53842_1252_1_11473 :
    Nat :=
  Nat.add ec53842_1252_1_11145 ec53842_1252_1_11090

@[reducible] noncomputable def ec53842_1252_1_11474 :
    Nat :=
  Nat.add ec53842_1252_1_10739 ec53842_1252_1_11284

@[reducible] noncomputable def ec53842_1252_1_11475 :
    Nat :=
  Nat.add ec53842_1252_1_10765 ec53842_1252_1_11280

@[reducible] noncomputable def ec53842_1252_1_11476 :
    Nat :=
  Nat.add ec53842_1252_1_10599 ec53842_1252_1_11318

@[reducible] noncomputable def ec53842_1252_1_11477 :
    Nat :=
  Nat.add ec53842_1252_1_11188 ec53842_1252_1_11069

@[reducible] noncomputable def ec53842_1252_1_11478 :
    Nat :=
  Nat.add ec53842_1252_1_11187 ec53842_1252_1_11072

@[reducible] noncomputable def ec53842_1252_1_11479 :
    Nat :=
  Nat.add ec53842_1252_1_10827 ec53842_1252_1_11285

@[reducible] noncomputable def ec53842_1252_1_11480 :
    Nat :=
  Nat.add ec53842_1252_1_11119 ec53842_1252_1_11166

@[reducible] noncomputable def ec53842_1252_1_11481 :
    Nat :=
  Nat.add ec53842_1252_1_10965 ec53842_1252_1_11248

@[reducible] noncomputable def ec53842_1252_1_11482 :
    Nat :=
  Nat.add ec53842_1252_1_11152 ec53842_1252_1_11135

@[reducible] noncomputable def ec53842_1252_1_11483 :
    Nat :=
  Nat.add ec53842_1252_1_10896 ec53842_1252_1_11276

@[reducible] noncomputable def ec53842_1252_1_11484 :
    Nat :=
  Nat.add ec53842_1252_1_10893 ec53842_1252_1_11281

@[reducible] noncomputable def ec53842_1252_1_11485 :
    Nat :=
  Nat.add ec53842_1252_1_11131 ec53842_1252_1_11171

@[reducible] noncomputable def ec53842_1252_1_11486 :
    Nat :=
  Nat.add ec53842_1252_1_10727 ec53842_1252_1_11330

@[reducible] noncomputable def ec53842_1252_1_11487 :
    Nat :=
  Nat.add ec53842_1252_1_10852 ec53842_1252_1_11301

@[reducible] noncomputable def ec53842_1252_1_11488 :
    Nat :=
  Nat.add ec53842_1252_1_10993 ec53842_1252_1_11263

@[reducible] noncomputable def ec53842_1252_1_11489 :
    Nat :=
  Nat.add ec53842_1252_1_11205 ec53842_1252_1_11125

@[reducible] noncomputable def ec53842_1252_1_11490 :
    Nat :=
  Nat.add ec53842_1252_1_11164 ec53842_1252_1_11176

@[reducible] noncomputable def ec53842_1252_1_11491 :
    Nat :=
  Nat.add ec53842_1252_1_11108 ec53842_1252_1_11224

@[reducible] noncomputable def ec53842_1252_1_11492 :
    Nat :=
  Nat.add ec53842_1252_1_10689 ec53842_1252_1_11367

@[reducible] noncomputable def ec53842_1252_1_11493 :
    Nat :=
  Nat.add ec53842_1252_1_10883 ec53842_1252_1_11327

@[reducible] noncomputable def ec53842_1252_1_11494 :
    Nat :=
  Nat.add ec53842_1252_1_10693 ec53842_1252_1_11372

@[reducible] noncomputable def ec53842_1252_1_11495 :
    Nat :=
  Nat.add ec53842_1252_1_10987 ec53842_1252_1_11304

@[reducible] noncomputable def ec53842_1252_1_11496 :
    Nat :=
  Nat.add ec53842_1252_1_11255 ec53842_1252_1_11095

@[reducible] noncomputable def ec53842_1252_1_11497 :
    Nat :=
  Nat.add ec53842_1252_1_10995 ec53842_1252_1_11305

@[reducible] noncomputable def ec53842_1252_1_11498 :
    Nat :=
  Nat.add ec53842_1252_1_11159 ec53842_1252_1_11221

@[reducible] noncomputable def ec53842_1252_1_11499 :
    Nat :=
  Nat.add ec53842_1252_1_11186 ec53842_1252_1_11200

@[reducible] noncomputable def ec53842_1252_1_11502 :
    Nat :=
  Nat.add ec53842_1252_1_11019 ec53842_1252_1_11313

@[reducible] noncomputable def ec53842_1252_1_11503 :
    Nat :=
  Nat.add ec53842_1252_1_11336 ec53842_1252_1_10981

@[reducible] noncomputable def ec53842_1252_1_11504 :
    Nat :=
  Nat.add ec53842_1252_1_10919 ec53842_1252_1_11360

@[reducible] noncomputable def ec53842_1252_1_11505 :
    Nat :=
  Nat.add ec53842_1252_1_10948 ec53842_1252_1_11351

@[reducible] noncomputable def ec53842_1252_1_11506 :
    Nat :=
  Nat.add ec53842_1252_1_11262 ec53842_1252_1_11136

@[reducible] noncomputable def ec53842_1252_1_11507 :
    Nat :=
  Nat.add ec53842_1252_1_11041 ec53842_1252_1_11321

@[reducible] noncomputable def ec53842_1252_1_11508 :
    Nat :=
  Nat.add ec53842_1252_1_11046 ec53842_1252_1_11315

@[reducible] noncomputable def ec53842_1252_1_11509 :
    Nat :=
  Nat.add ec53842_1252_1_10777 ec53842_1252_1_11397

@[reducible] noncomputable def ec53842_1252_1_11510 :
    Nat :=
  Nat.add ec53842_1252_1_11126 ec53842_1252_1_11298

@[reducible] noncomputable def ec53842_1252_1_11511 :
    Nat :=
  Nat.add ec53842_1252_1_11217 ec53842_1252_1_11233

@[reducible] noncomputable def ec53842_1252_1_11512 :
    Nat :=
  Nat.add ec53842_1252_1_11196 ec53842_1252_1_11249

@[reducible] noncomputable def ec53842_1252_1_11513 :
    Nat :=
  Nat.add ec53842_1252_1_10441 ec53842_1252_1_11434

@[reducible] noncomputable def ec53842_1252_1_11514 :
    Nat :=
  Nat.add ec53842_1252_1_10831 ec53842_1252_1_11404

@[reducible] noncomputable def ec53842_1252_1_11515 :
    Nat :=
  Nat.add ec53842_1252_1_11292 ec53842_1252_1_11172

@[reducible] noncomputable def ec53842_1252_1_11516 :
    Nat :=
  Nat.add ec53842_1252_1_11218 ec53842_1252_1_11265

@[reducible] noncomputable def ec53842_1252_1_11517 :
    Nat :=
  Nat.add ec53842_1252_1_11017 ec53842_1252_1_11382

@[reducible] noncomputable def ec53842_1252_1_11519 :
    Nat :=
  Nat.add ec53842_1252_1_11282 ec53842_1252_1_11213

@[reducible] noncomputable def ec53842_1252_1_11520 :
    Nat :=
  Nat.add ec53842_1252_1_11192 ec53842_1252_1_11309

@[reducible] noncomputable def ec53842_1252_1_11521 :
    Nat :=
  Nat.add ec53842_1252_1_11060 ec53842_1252_1_11380

@[reducible] noncomputable def ec53842_1252_1_11522 :
    Nat :=
  Nat.add ec53842_1252_1_11277 ec53842_1252_1_11227

@[reducible] noncomputable def ec53842_1252_1_11523 :
    Nat :=
  Nat.add ec53842_1252_1_11274 ec53842_1252_1_11234

@[reducible] noncomputable def ec53842_1252_1_11524 :
    Nat :=
  Nat.add ec53842_1252_1_11328 ec53842_1252_1_11170

@[reducible] noncomputable def ec53842_1252_1_11525 :
    Nat :=
  Nat.add ec53842_1252_1_11191 ec53842_1252_1_11317

@[reducible] noncomputable def ec53842_1252_1_11526 :
    Nat :=
  Nat.add ec53842_1252_1_11168 ec53842_1252_1_11337

@[reducible] noncomputable def ec53842_1252_1_11527 :
    Nat :=
  Nat.add ec53842_1252_1_11223 ec53842_1252_1_11297

@[reducible] noncomputable def ec53842_1252_1_11528 :
    Nat :=
  Nat.add ec53842_1252_1_10905 ec53842_1252_1_11426

@[reducible] noncomputable def ec53842_1252_1_11529 :
    Nat :=
  Nat.add ec53842_1252_1_11270 ec53842_1252_1_11258

@[reducible] noncomputable def ec53842_1252_1_11530 :
    Nat :=
  Nat.add ec53842_1252_1_10829 ec53842_1252_1_11437

@[reducible] noncomputable def ec53842_1252_1_11531 :
    Nat :=
  Nat.add ec53842_1252_1_11264 ec53842_1252_1_11275

@[reducible] noncomputable def ec53842_1252_1_11532 :
    Nat :=
  Nat.add ec53842_1252_1_11325 ec53842_1252_1_11215

@[reducible] noncomputable def ec53842_1252_1_11533 :
    Nat :=
  Nat.add ec53842_1252_1_11326 ec53842_1252_1_11214

@[reducible] noncomputable def ec53842_1252_1_11534 :
    Nat :=
  Nat.add ec53842_1252_1_11115 ec53842_1252_1_11385

@[reducible] noncomputable def ec53842_1252_1_11535 :
    Nat :=
  Nat.add ec53842_1252_1_11222 ec53842_1252_1_11319

@[reducible] noncomputable def ec53842_1252_1_11536 :
    Nat :=
  Nat.add ec53842_1252_1_11151 ec53842_1252_1_11375

@[reducible] noncomputable def ec53842_1252_1_11537 :
    Nat :=
  Nat.add ec53842_1252_1_11178 ec53842_1252_1_11368

@[reducible] noncomputable def ec53842_1252_1_11538 :
    Nat :=
  Nat.add ec53842_1252_1_11312 ec53842_1252_1_11242

@[reducible] noncomputable def ec53842_1252_1_11539 :
    Nat :=
  Nat.add ec53842_1252_1_11177 ec53842_1252_1_11371

@[reducible] noncomputable def ec53842_1252_1_11542 :
    Nat :=
  Nat.add ec53842_1252_1_11290 ec53842_1252_1_11299

@[reducible] noncomputable def ec53842_1252_1_11543 :
    Nat :=
  Nat.add ec53842_1252_1_11300 ec53842_1252_1_11295

@[reducible] noncomputable def ec53842_1252_1_11544 :
    Nat :=
  Nat.add ec53842_1252_1_11116 ec53842_1252_1_11409

@[reducible] noncomputable def ec53842_1252_1_11545 :
    Nat :=
  Nat.add ec53842_1252_1_11117 ec53842_1252_1_11408

@[reducible] noncomputable def ec53842_1252_1_11546 :
    Nat :=
  Nat.add ec53842_1252_1_11296 ec53842_1252_1_11303

@[reducible] noncomputable def ec53842_1252_1_11547 :
    Nat :=
  Nat.add ec53842_1252_1_11097 ec53842_1252_1_11422

@[reducible] noncomputable def ec53842_1252_1_11548 :
    Nat :=
  Nat.add ec53842_1252_1_11240 ec53842_1252_1_11364

@[reducible] noncomputable def ec53842_1252_1_11551 :
    Nat :=
  Nat.add ec53842_1252_1_11388 ec53842_1252_1_11211

@[reducible] noncomputable def ec53842_1252_1_11552 :
    Nat :=
  Nat.add ec53842_1252_1_11338 ec53842_1252_1_11288

@[reducible] noncomputable def ec53842_1252_1_11555 :
    Nat :=
  Nat.add ec53842_1252_1_11306 ec53842_1252_1_11361

@[reducible] noncomputable def ec53842_1252_1_11556 :
    Nat :=
  Nat.add ec53842_1252_1_11250 ec53842_1252_1_11396

@[reducible] noncomputable def ec53842_1252_1_11558 :
    Nat :=
  Nat.add ec53842_1252_1_11225 ec53842_1252_1_11418

@[reducible] noncomputable def ec53842_1252_1_11559 :
    Nat :=
  Nat.add ec53842_1252_1_11138 ec53842_1252_1_11463

@[reducible] noncomputable def ec53842_1252_1_11560 :
    Nat :=
  Nat.add ec53842_1252_1_11355 ec53842_1252_1_11373

@[reducible] noncomputable def ec53842_1252_1_11561 :
    Nat :=
  Nat.add ec53842_1252_1_11153 ec53842_1252_1_11466

@[reducible] noncomputable def ec53842_1252_1_11562 :
    Nat :=
  Nat.add ec53842_1252_1_11374 ec53842_1252_1_11370

@[reducible] noncomputable def ec53842_1252_1_11563 :
    Nat :=
  Nat.add ec53842_1252_1_11283 ec53842_1252_1_11428

@[reducible] noncomputable def ec53842_1252_1_11564 :
    Nat :=
  Nat.add ec53842_1252_1_11219 ec53842_1252_1_11460

@[reducible] noncomputable def ec53842_1252_1_11565 :
    Nat :=
  Nat.add ec53842_1252_1_11308 ec53842_1252_1_11423

@[reducible] noncomputable def ec53842_1252_1_11567 :
    Nat :=
  Nat.add ec53842_1252_1_11291 ec53842_1252_1_11433

@[reducible] noncomputable def ec53842_1252_1_11568 :
    Nat :=
  Nat.add ec53842_1252_1_11417 ec53842_1252_1_11324

@[reducible] noncomputable def ec53842_1252_1_11569 :
    Nat :=
  Nat.add ec53842_1252_1_11009 ec53842_1252_1_11500

@[reducible] noncomputable def ec53842_1252_1_11570 :
    Nat :=
  Nat.add ec53842_1252_1_11359 ec53842_1252_1_11401

@[reducible] noncomputable def ec53842_1252_1_11571 :
    Nat :=
  Nat.add ec53842_1252_1_11387 ec53842_1252_1_11377

@[reducible] noncomputable def ec53842_1252_1_11572 :
    Nat :=
  Nat.add ec53842_1252_1_11340 ec53842_1252_1_11410

@[reducible] noncomputable def ec53842_1252_1_11573 :
    Nat :=
  Nat.add ec53842_1252_1_11362 ec53842_1252_1_11403

@[reducible] noncomputable def ec53842_1252_1_11575 :
    Nat :=
  Nat.add ec53842_1252_1_11266 ec53842_1252_1_11459

@[reducible] noncomputable def ec53842_1252_1_11576 :
    Nat :=
  Nat.add ec53842_1252_1_11354 ec53842_1252_1_11429

@[reducible] noncomputable def ec53842_1252_1_11577 :
    Nat :=
  Nat.add ec53842_1252_1_11207 ec53842_1252_1_11486

@[reducible] noncomputable def ec53842_1252_1_11578 :
    Nat :=
  Nat.add ec53842_1252_1_11366 ec53842_1252_1_11432

@[reducible] noncomputable def ec53842_1252_1_11579 :
    Nat :=
  Nat.add ec53842_1252_1_11376 ec53842_1252_1_11424

@[reducible] noncomputable def ec53842_1252_1_11581 :
    Nat :=
  Nat.add ec53842_1252_1_11436 ec53842_1252_1_11363

@[reducible] noncomputable def ec53842_1252_1_11582 :
    Nat :=
  Nat.add ec53842_1252_1_11383 ec53842_1252_1_11421

@[reducible] noncomputable def ec53842_1252_1_11583 :
    Nat :=
  Nat.add ec53842_1252_1_11407 ec53842_1252_1_11398

@[reducible] noncomputable def ec53842_1252_1_11584 :
    Nat :=
  Nat.add ec53842_1252_1_11356 ec53842_1252_1_11445

@[reducible] noncomputable def ec53842_1252_1_11585 :
    Nat :=
  Nat.add ec53842_1252_1_11345 ec53842_1252_1_11455

@[reducible] noncomputable def ec53842_1252_1_11586 :
    Nat :=
  Nat.add ec53842_1252_1_11104 ec53842_1252_1_11513

@[reducible] noncomputable def ec53842_1252_1_11587 :
    Nat :=
  Nat.add ec53842_1252_1_11430 ec53842_1252_1_11389

@[reducible] noncomputable def ec53842_1252_1_11588 :
    Nat :=
  Nat.add ec53842_1252_1_11400 ec53842_1252_1_11414

@[reducible] noncomputable def ec53842_1252_1_11589 :
    Nat :=
  Nat.add ec53842_1252_1_11347 ec53842_1252_1_11461

@[reducible] noncomputable def ec53842_1252_1_11590 :
    Nat :=
  Nat.add ec53842_1252_1_11253 ec53842_1252_1_11491

@[reducible] noncomputable def ec53842_1252_1_11591 :
    Nat :=
  Nat.add ec53842_1252_1_11438 ec53842_1252_1_11391

@[reducible] noncomputable def ec53842_1252_1_11592 :
    Nat :=
  Nat.add ec53842_1252_1_11335 ec53842_1252_1_11473

@[reducible] noncomputable def ec53842_1252_1_11593 :
    Nat :=
  Nat.add ec53842_1252_1_11245 ec53842_1252_1_11494

@[reducible] noncomputable def ec53842_1252_1_11594 :
    Nat :=
  Nat.add ec53842_1252_1_11254 ec53842_1252_1_11496

@[reducible] noncomputable def ec53842_1252_1_11595 :
    Nat :=
  Nat.add ec53842_1252_1_11427 ec53842_1252_1_11425

@[reducible] noncomputable def ec53842_1252_1_11596 :
    Nat :=
  Nat.add ec53842_1252_1_11358 ec53842_1252_1_11477

@[reducible] noncomputable def ec53842_1252_1_11597 :
    Nat :=
  Nat.add ec53842_1252_1_11357 ec53842_1252_1_11478

@[reducible] noncomputable def ec53842_1252_1_11598 :
    Nat :=
  Nat.add ec53842_1252_1_11413 ec53842_1252_1_11440

@[reducible] noncomputable def ec53842_1252_1_11599 :
    Nat :=
  Nat.add ec53842_1252_1_11384 ec53842_1252_1_11467

@[reducible] noncomputable def ec53842_1252_1_11600 :
    Nat :=
  Nat.add ec53842_1252_1_11349 ec53842_1252_1_11484

@[reducible] noncomputable def ec53842_1252_1_11601 :
    Nat :=
  Nat.add ec53842_1252_1_11454 ec53842_1252_1_11416

@[reducible] noncomputable def ec53842_1252_1_11602 :
    Nat :=
  Nat.add ec53842_1252_1_11453 ec53842_1252_1_11415

@[reducible] noncomputable def ec53842_1252_1_11603 :
    Nat :=
  Nat.add ec53842_1252_1_11352 ec53842_1252_1_11490

@[reducible] noncomputable def ec53842_1252_1_11604 :
    Nat :=
  Nat.add ec53842_1252_1_11246 ec53842_1252_1_11515

@[reducible] noncomputable def ec53842_1252_1_11605 :
    Nat :=
  Nat.add ec53842_1252_1_11435 ec53842_1252_1_11451

@[reducible] noncomputable def ec53842_1252_1_11606 :
    Nat :=
  Nat.add ec53842_1252_1_11261 ec53842_1252_1_11516

@[reducible] noncomputable def ec53842_1252_1_11607 :
    Nat :=
  Nat.add ec53842_1252_1_11452 ec53842_1252_1_11442

@[reducible] noncomputable def ec53842_1252_1_11608 :
    Nat :=
  Nat.add ec53842_1252_1_11439 ec53842_1252_1_11465

@[reducible] noncomputable def ec53842_1252_1_11609 :
    Nat :=
  Nat.add ec53842_1252_1_11420 ec53842_1252_1_11479

@[reducible] noncomputable def ec53842_1252_1_11610 :
    Nat :=
  Nat.add ec53842_1252_1_11406 ec53842_1252_1_11487

@[reducible] noncomputable def ec53842_1252_1_11612 :
    Nat :=
  Nat.add ec53842_1252_1_11365 ec53842_1252_1_11507

@[reducible] noncomputable def ec53842_1252_1_11613 :
    Nat :=
  Nat.add ec53842_1252_1_11394 ec53842_1252_1_11499

@[reducible] noncomputable def ec53842_1252_1_11614 :
    Nat :=
  Nat.add ec53842_1252_1_11470 ec53842_1252_1_11449

@[reducible] noncomputable def ec53842_1252_1_11615 :
    Nat :=
  Nat.add ec53842_1252_1_11381 ec53842_1252_1_11508

@[reducible] noncomputable def ec53842_1252_1_11616 :
    Nat :=
  Nat.add ec53842_1252_1_11390 ec53842_1252_1_11504

@[reducible] noncomputable def ec53842_1252_1_11618 :
    Nat :=
  Nat.add ec53842_1252_1_11353 ec53842_1252_1_11525

@[reducible] noncomputable def ec53842_1252_1_11619 :
    Nat :=
  Nat.add ec53842_1252_1_11320 ec53842_1252_1_11547

@[reducible] noncomputable def ec53842_1252_1_11620 :
    Nat :=
  Nat.add ec53842_1252_1_11471 ec53842_1252_1_11485

@[reducible] noncomputable def ec53842_1252_1_11621 :
    Nat :=
  Nat.add ec53842_1252_1_11475 ec53842_1252_1_11480

@[reducible] noncomputable def ec53842_1252_1_11622 :
    Nat :=
  Nat.add ec53842_1252_1_11392 ec53842_1252_1_11527

@[reducible] noncomputable def ec53842_1252_1_11623 :
    Nat :=
  Nat.add ec53842_1252_1_11503 ec53842_1252_1_11457

@[reducible] noncomputable def ec53842_1252_1_11624 :
    Nat :=
  Nat.add ec53842_1252_1_11474 ec53842_1252_1_11492

@[reducible] noncomputable def ec53842_1252_1_11625 :
    Nat :=
  Nat.add ec53842_1252_1_11498 ec53842_1252_1_11468

@[reducible] noncomputable def ec53842_1252_1_11626 :
    Nat :=
  Nat.add ec53842_1252_1_11411 ec53842_1252_1_11528

@[reducible] noncomputable def ec53842_1252_1_11629 :
    Nat :=
  Nat.add ec53842_1252_1_11489 ec53842_1252_1_11495

@[reducible] noncomputable def ec53842_1252_1_11630 :
    Nat :=
  Nat.add ec53842_1252_1_11483 ec53842_1252_1_11506

@[reducible] noncomputable def ec53842_1252_1_11634 :
    Nat :=
  Nat.add ec53842_1252_1_11464 ec53842_1252_1_11529

@[reducible] noncomputable def ec53842_1252_1_11635 :
    Nat :=
  Nat.add ec53842_1252_1_11488 ec53842_1252_1_11518

@[reducible] noncomputable def ec53842_1252_1_11636 :
    Nat :=
  Nat.add ec53842_1252_1_11259 ec53842_1252_1_11586

@[reducible] noncomputable def ec53842_1252_1_11638 :
    Nat :=
  Nat.add ec53842_1252_1_11448 ec53842_1252_1_11551

@[reducible] noncomputable def ec53842_1252_1_11639 :
    Nat :=
  Nat.add ec53842_1252_1_11450 ec53842_1252_1_11553

@[reducible] noncomputable def ec53842_1252_1_11640 :
    Nat :=
  Nat.add ec53842_1252_1_11399 ec53842_1252_1_11563

@[reducible] noncomputable def ec53842_1252_1_11641 :
    Nat :=
  Nat.add ec53842_1252_1_11514 ec53842_1252_1_11512

@[reducible] noncomputable def ec53842_1252_1_11642 :
    Nat :=
  Nat.add ec53842_1252_1_11493 ec53842_1252_1_11548

@[reducible] noncomputable def ec53842_1252_1_11643 :
    Nat :=
  Nat.add ec53842_1252_1_11444 ec53842_1252_1_11567

@[reducible] noncomputable def ec53842_1252_1_11644 :
    Nat :=
  Nat.add ec53842_1252_1_11519 ec53842_1252_1_11526

@[reducible] noncomputable def ec53842_1252_1_11645 :
    Nat :=
  Nat.add ec53842_1252_1_11538 ec53842_1252_1_11522

@[reducible] noncomputable def ec53842_1252_1_11646 :
    Nat :=
  Nat.add ec53842_1252_1_11542 ec53842_1252_1_11524

@[reducible] noncomputable def ec53842_1252_1_11647 :
    Nat :=
  Nat.add ec53842_1252_1_11476 ec53842_1252_1_11572

@[reducible] noncomputable def ec53842_1252_1_11648 :
    Nat :=
  Nat.add ec53842_1252_1_11533 ec53842_1252_1_11541

@[reducible] noncomputable def ec53842_1252_1_11649 :
    Nat :=
  Nat.add ec53842_1252_1_11532 ec53842_1252_1_11540

@[reducible] noncomputable def ec53842_1252_1_11650 :
    Nat :=
  Nat.add ec53842_1252_1_11472 ec53842_1252_1_11580

@[reducible] noncomputable def ec53842_1252_1_11651 :
    Nat :=
  Nat.add ec53842_1252_1_11419 ec53842_1252_1_11604

@[reducible] noncomputable def ec53842_1252_1_11653 :
    Nat :=
  Nat.add ec53842_1252_1_11497 ec53842_1252_1_11576

@[reducible] noncomputable def ec53842_1252_1_11654 :
    Nat :=
  Nat.add ec53842_1252_1_11569 ec53842_1252_1_11510

@[reducible] noncomputable def ec53842_1252_1_11655 :
    Nat :=
  Nat.add ec53842_1252_1_11520 ec53842_1252_1_11560

@[reducible] noncomputable def ec53842_1252_1_11656 :
    Nat :=
  Nat.add ec53842_1252_1_11511 ec53842_1252_1_11577

@[reducible] noncomputable def ec53842_1252_1_11657 :
    Nat :=
  Nat.add ec53842_1252_1_11505 ec53842_1252_1_11584

@[reducible] noncomputable def ec53842_1252_1_11658 :
    Nat :=
  Nat.add ec53842_1252_1_11501 ec53842_1252_1_11592

@[reducible] noncomputable def ec53842_1252_1_11661 :
    Nat :=
  Nat.add ec53842_1252_1_11543 ec53842_1252_1_11568

@[reducible] noncomputable def ec53842_1252_1_11662 :
    Nat :=
  Nat.add ec53842_1252_1_11521 ec53842_1252_1_11593

@[reducible] noncomputable def ec53842_1252_1_11663 :
    Nat :=
  Nat.add ec53842_1252_1_11539 ec53842_1252_1_11588

@[reducible] noncomputable def ec53842_1252_1_11664 :
    Nat :=
  Nat.add ec53842_1252_1_11583 ec53842_1252_1_11559

@[reducible] noncomputable def ec53842_1252_1_11665 :
    Nat :=
  Nat.add ec53842_1252_1_11535 ec53842_1252_1_11612

@[reducible] noncomputable def ec53842_1252_1_11667 :
    Nat :=
  Nat.add ec53842_1252_1_11562 ec53842_1252_1_11600

@[reducible] noncomputable def ec53842_1252_1_11668 :
    Nat :=
  Nat.add ec53842_1252_1_11587 ec53842_1252_1_11591

@[reducible] noncomputable def ec53842_1252_1_11669 :
    Nat :=
  Nat.add ec53842_1252_1_11570 ec53842_1252_1_11605

@[reducible] noncomputable def ec53842_1252_1_11670 :
    Nat :=
  Nat.add ec53842_1252_1_11598 ec53842_1252_1_11585

@[reducible] noncomputable def ec53842_1252_1_11671 :
    Nat :=
  Nat.add ec53842_1252_1_11555 ec53842_1252_1_11621

@[reducible] noncomputable def ec53842_1252_1_11672 :
    Nat :=
  Nat.add ec53842_1252_1_11581 ec53842_1252_1_11607

@[reducible] noncomputable def ec53842_1252_1_11673 :
    Nat :=
  Nat.add ec53842_1252_1_11595 ec53842_1252_1_11599

@[reducible] noncomputable def ec53842_1252_1_11674 :
    Nat :=
  Nat.add ec53842_1252_1_11578 ec53842_1252_1_11608

@[reducible] noncomputable def ec53842_1252_1_11675 :
    Nat :=
  Nat.add ec53842_1252_1_11556 ec53842_1252_1_11626

@[reducible] noncomputable def ec53842_1252_1_11676 :
    Nat :=
  Nat.add ec53842_1252_1_11557 ec53842_1252_1_11625

@[reducible] noncomputable def ec53842_1252_1_11677 :
    Nat :=
  Nat.add ec53842_1252_1_11582 ec53842_1252_1_11614

@[reducible] noncomputable def ec53842_1252_1_11678 :
    Nat :=
  Nat.add ec53842_1252_1_11571 ec53842_1252_1_11620

@[reducible] noncomputable def ec53842_1252_1_11680 :
    Nat :=
  Nat.add ec53842_1252_1_11575 ec53842_1252_1_11624

@[reducible] noncomputable def ec53842_1252_1_11681 :
    Nat :=
  Nat.add ec53842_1252_1_11622 ec53842_1252_1_11589

@[reducible] noncomputable def ec53842_1252_1_11682 :
    Nat :=
  Nat.add ec53842_1252_1_11616 ec53842_1252_1_11610

@[reducible] noncomputable def ec53842_1252_1_11683 :
    Nat :=
  Nat.add ec53842_1252_1_11615 ec53842_1252_1_11623

@[reducible] noncomputable def ec53842_1252_1_11684 :
    Nat :=
  Nat.add ec53842_1252_1_11606 ec53842_1252_1_11629

@[reducible] noncomputable def ec53842_1252_1_11687 :
    Nat :=
  Nat.add ec53842_1252_1_11603 ec53842_1252_1_11644

@[reducible] noncomputable def ec53842_1252_1_11690 :
    Nat :=
  Nat.add ec53842_1252_1_11619 ec53842_1252_1_11654

@[reducible] noncomputable def ec53842_1252_1_11691 :
    Nat :=
  Nat.add ec53842_1252_1_11640 ec53842_1252_1_11656

@[reducible] noncomputable def ec53842_1252_1_11692 :
    Nat :=
  Nat.add ec53842_1252_1_11645 ec53842_1252_1_11653

@[reducible] noncomputable def ec53842_1252_1_11693 :
    Nat :=
  Nat.add ec53842_1252_1_11636 ec53842_1252_1_11668

@[reducible] noncomputable def ec53842_1252_1_11694 :
    Nat :=
  Nat.add ec53842_1252_1_11655 ec53842_1252_1_11674

@[reducible] noncomputable def ec53842_1252_1_11695 :
    Nat :=
  Nat.add ec53842_1252_1_11665 ec53842_1252_1_11664

@[reducible] noncomputable def ec53842_1252_1_11696 :
    Nat :=
  Nat.add ec53842_1252_1_11662 ec53842_1252_1_11682

@[reducible] noncomputable def ec53842_1252_1_11697 :
    Nat :=
  Nat.add ec53842_1252_1_11675 ec53842_1252_1_11670

@[reducible] noncomputable def ec53842_1252_1_11698 :
    Nat :=
  Nat.add ec53842_1252_1_11690 ec53842_1252_1_11680

@[reducible] noncomputable def ec53842_1252_1_11707 :
    Nat :=
  Nat.add ec53842_1252_1_11696 ec53842_1252_1_11698

@[reducible] noncomputable def ec53842_1252_1_11752 :
    (ι : Type) → Fintype ι → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (ι : Type) (ec_h0 : Fintype ι) ↦ ec53842_1252_1_4862 ι ec_h0

@[reducible] noncomputable def ec53842_1252_1_11769 :
    (ι : Type) → Fintype ι → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (ι : Type) (ec_h0 : Fintype ι) ↦ ec53842_1252_1_3631 ι ec_h0

@[reducible] noncomputable def ec53842_1252_1_11865 :
    (ι : Type) → Fintype ι → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C : Nat) ↦ ec53842_1252_1_8244 ι ec_h0 C

@[reducible] noncomputable def ec53842_1252_1_11866 :
    (ι : Type) → Fintype ι → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (ι : Type) (ec_h0 : Fintype ι) (c : Nat) ↦ ec53842_1252_1_8910 ι ec_h0 c

@[reducible] noncomputable def ec53842_1252_1_11910 :
    (ι : Type) → Fintype ι → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C : Nat) ↦ ec53842_1252_1_5722 ι ec_h0 C

@[reducible] noncomputable def ec53842_1252_1_12028 :
    (ι : Type) → Fintype ι → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c : Nat) ↦ ec53842_1252_1_8317 ι ec_h0 C c

@[reducible] noncomputable def ec53842_1252_1_12240 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (d : Nat) ↦ ec53842_1252_1_639 (ec53842_1252_1_12149 d)

@[reducible] noncomputable def ec53842_1252_1_12346 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7229376401295482465134849740800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7229376401295482465134849740800) ec53842_1252_1_363) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7229376401295482465134849740800) ec53842_1252_1_363 (ec53842_1252_1_11878 s) ec53842_1252_1_4474

@[reducible] noncomputable def ec53842_1252_1_12349 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14458752802590964930269699481200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14458752802590964930269699481200) ec53842_1252_1_470) :=
  fun (s : Nat) ↦ ec53842_1252_1_654 (ec53842_1252_1_12175 s) ec53842_1252_1_4390

@[reducible] noncomputable def ec53842_1252_1_12352 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2901421967075110019452115606000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2901421967075110019452115606000) ec53842_1252_1_316) :=
  fun (s : Nat) ↦ ec53842_1252_1_475 (ec53842_1252_1_12192 s) ec53842_1252_1_1396

@[reducible] noncomputable def ec53842_1252_1_12357 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36028522141319172) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36028522141319172) ec53842_1252_1_113) :=
  fun (k : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 36028522141319172) ec53842_1252_1_113 (ec53842_1252_1_11895 k) ec53842_1252_1_1492

@[reducible] noncomputable def ec53842_1252_1_12361 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 158456325028528675049646850028) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 158456325028528675049646850028) ec53842_1252_1_202) :=
  fun (d : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 158456325028528675049646850028) ec53842_1252_1_202 (ec53842_1252_1_11906 d) ec53842_1252_1_1739

@[reducible] noncomputable def ec53842_1252_1_12363 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14458752802590964930269699481200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14458752802590964930269699481200) ec53842_1252_1_470) :=
  fun (s : Nat) ↦ ec53842_1252_1_654 ec53842_1252_1_2813 (ec53842_1252_1_12087 s)

@[reducible] noncomputable def ec53842_1252_1_12368 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) ec53842_1252_1_468) :=
  fun (d : Nat) ↦ ec53842_1252_1_852 ec53842_1252_1_2622 (ec53842_1252_1_12152 d)

@[reducible] noncomputable def ec53842_1252_1_12369 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  fun (s : Nat) ↦ ec53842_1252_1_225 (ec53842_1252_1_11948 s) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

@[reducible] noncomputable def ec53842_1252_1_12379 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14458752802590964930269699481200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14458752802590964930269699481200) ec53842_1252_1_470) :=
  fun (s : Nat) ↦ ec53842_1252_1_654 (ec53842_1252_1_12209 s) ec53842_1252_1_4390

@[reducible] noncomputable def ec53842_1252_1_12388 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4835703278458516694630412) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278458516694630412) ec53842_1252_1_166) :=
  fun (k : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4835703278458516694630412) ec53842_1252_1_166 (ec53842_1252_1_11842 k) ec53842_1252_1_1579

@[reducible] noncomputable def ec53842_1252_1_12392 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec53842_1252_1_69) :=
  fun (d : Nat) ↦ ec53842_1252_1_511 (ec53842_1252_1_12212 d) ec53842_1252_1_1555

@[reducible] noncomputable def ec53842_1252_1_12395 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (nat_lit 1)) :=
  fun (s : Nat) ↦ ec53842_1252_1_89 (ec53842_1252_1_11948 s) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16))

@[reducible] noncomputable def ec53842_1252_1_12398 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 872305872233851041640412622529434379904500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 872305872233851041640412622529434379904500) ec53842_1252_1_465) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 872305872233851041640412622529434379904500) ec53842_1252_1_465 (ec53842_1252_1_11923 s) ec53842_1252_1_3147

@[reducible] noncomputable def ec53842_1252_1_12399 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 11805826135181582804451328) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11805826135181582804451328) ec53842_1252_1_265) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 11805826135181582804451328) ec53842_1252_1_265 (ec53842_1252_1_11914 s) ec53842_1252_1_1384

@[reducible] noncomputable def ec53842_1252_1_12404 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec53842_1252_1_519) :=
  fun (d : Nat) ↦ ec53842_1252_1_684 (ec53842_1252_1_12212 d) ec53842_1252_1_4563

@[reducible] noncomputable def ec53842_1252_1_12415 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4718596) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4718596) ec53842_1252_1_40) :=
  fun (s : Nat) ↦ ec53842_1252_1_433 (ec53842_1252_1_12151 s) ec53842_1252_1_1571

@[reducible] noncomputable def ec53842_1252_1_12420 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 186722937097108572655058948) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 186722937097108572655058948) ec53842_1252_1_14) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 186722937097108572655058948) ec53842_1252_1_14 (ec53842_1252_1_11923 s) ec53842_1252_1_1566

@[reducible] noncomputable def ec53842_1252_1_12421 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4835703278458516699086880) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278458516699086880) ec53842_1252_1_449) :=
  fun (k : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4835703278458516699086880) ec53842_1252_1_449 (ec53842_1252_1_11842 k) ec53842_1252_1_4405

@[reducible] noncomputable def ec53842_1252_1_12423 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2374304925357441124) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2374304925357441124) ec53842_1252_1_3) :=
  fun (k : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2374304925357441124) ec53842_1252_1_3 (ec53842_1252_1_11895 k) ec53842_1252_1_1458

@[reducible] noncomputable def ec53842_1252_1_12424 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 22817686625591736935594303684628) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22817686625591736935594303684628) ec53842_1252_1_253) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 22817686625591736935594303684628) ec53842_1252_1_253 (ec53842_1252_1_11852 s) ec53842_1252_1_1528

@[reducible] noncomputable def ec53842_1252_1_12428 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3600127704648171500445806374896543088) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3600127704648171500445806374896543088) ec53842_1252_1_374) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3600127704648171500445806374896543088) ec53842_1252_1_374 (ec53842_1252_1_11878 s) ec53842_1252_1_3141

@[reducible] noncomputable def ec53842_1252_1_12431 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec53842_1252_1_647) :=
  fun (d : Nat) ↦ ec53842_1252_1_1143 (ec53842_1252_1_12212 d) ec53842_1252_1_5596

@[reducible] noncomputable def ec53842_1252_1_12432 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 120892581961462917480172400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 120892581961462917480172400) ec53842_1252_1_262) :=
  fun (s : Nat) ↦ ec53842_1252_1_434 (ec53842_1252_1_12182 s) ec53842_1252_1_1628

@[reducible] noncomputable def ec53842_1252_1_12433 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 169249614746048084468043740) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 169249614746048084468043740) ec53842_1252_1_424) :=
  fun (k : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 169249614746048084468043740) ec53842_1252_1_424 (ec53842_1252_1_11895 k) ec53842_1252_1_4372

@[reducible] noncomputable def ec53842_1252_1_12435 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2748758097940004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2748758097940004) ec53842_1252_1_149) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2748758097940004) ec53842_1252_1_149 (ec53842_1252_1_11852 s) ec53842_1252_1_1434

@[reducible] noncomputable def ec53842_1252_1_12437 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec53842_1252_1_62) :=
  fun (d : Nat) ↦ ec53842_1252_1_3159 (ec53842_1252_1_12270 d)

@[reducible] noncomputable def ec53842_1252_1_12442 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 49000660836615138741013749567003868790784) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 49000660836615138741013749567003868790784) ec53842_1252_1_172) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 49000660836615138741013749567003868790784) ec53842_1252_1_172 (ec53842_1252_1_11852 s) ec53842_1252_1_1440

@[reducible] noncomputable def ec53842_1252_1_12444 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2374304925246030024) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2374304925246030024) ec53842_1252_1_276) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2374304925246030024) ec53842_1252_1_276 (ec53842_1252_1_11878 s) ec53842_1252_1_1552

@[reducible] noncomputable def ec53842_1252_1_12449 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1208925819614629174771719000800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1208925819614629174771719000800) ec53842_1252_1_500) :=
  fun (s : Nat) ↦ ec53842_1252_1_721 (ec53842_1252_1_12215 s) ec53842_1252_1_4387

@[reducible] noncomputable def ec53842_1252_1_12451 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 19342813113834066796347696) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19342813113834066796347696) ec53842_1252_1_423) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 19342813113834066796347696) ec53842_1252_1_423 (ec53842_1252_1_11852 s) ec53842_1252_1_4446

@[reducible] noncomputable def ec53842_1252_1_12454 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 158456325028528675049646850008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 158456325028528675049646850008) ec53842_1252_1_228) :=
  fun (d : Nat) ↦ ec53842_1252_1_447 (ec53842_1252_1_12212 d) ec53842_1252_1_1667

@[reducible] noncomputable def ec53842_1252_1_12456 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2901421967075110019452115606000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2901421967075110019452115606000) ec53842_1252_1_554) :=
  fun (s : Nat) ↦ ec53842_1252_1_677 (ec53842_1252_1_12082 s) ec53842_1252_1_3151

@[reducible] noncomputable def ec53842_1252_1_12486 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec53842_1252_1_62) :=
  fun (s : Nat) ↦ ec53842_1252_1_1876 (ec53842_1252_1_12369 s)

@[reducible] noncomputable def ec53842_1252_1_12487 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec53842_1252_1_62) :=
  fun (s : Nat) ↦ ec53842_1252_1_539 (ec53842_1252_1_12322 s) ec53842_1252_1_1971

@[reducible] noncomputable def ec53842_1252_1_12491 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (d : Nat) ↦ ec53842_1252_1_1195 (ec53842_1252_1_12404 d)

@[reducible] noncomputable def ec53842_1252_1_12495 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec53842_1252_1_464 (ec53842_1252_1_12108 d)

@[reducible] noncomputable def ec53842_1252_1_12498 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec53842_1252_1_69) :=
  fun (s : Nat) ↦ ec53842_1252_1_511 (ec53842_1252_1_12322 s) ec53842_1252_1_2062

@[reducible] noncomputable def ec53842_1252_1_12500 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20615485181679236) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20615485181679236) (nat_lit 1)) :=
  fun (s : Nat) ↦ ec53842_1252_1_101 (ec53842_1252_1_12215 s) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20615485181679236))

@[reducible] noncomputable def ec53842_1252_1_12502 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (nat_lit 1)) :=
  fun (d : Nat) ↦ ec53842_1252_1_89 (ec53842_1252_1_12212 d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16))

@[reducible] noncomputable def ec53842_1252_1_12510 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2535301200335566221169387691409408100) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2535301200335566221169387691409408100) (nat_lit 1)) :=
  fun (s : Nat) ↦ ec53842_1252_1_182 (ec53842_1252_1_12207 s) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2535301200335566221169387691409408100))

@[reducible] noncomputable def ec53842_1252_1_12513 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec53842_1252_1_62) :=
  fun (C d : Nat) ↦ ec53842_1252_1_1217 C (ec53842_1252_1_12283 C d)

@[reducible] noncomputable def ec53842_1252_1_12514 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec53842_1252_1_519) :=
  fun (d : Nat) ↦ ec53842_1252_1_11756 d (ec53842_1252_1_12217 d)

@[reducible] noncomputable def ec53842_1252_1_12516 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 311537811512089657728718793760513196052) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 311537811512089657728718793760513196052) ec53842_1252_1_364) :=
  fun (s : Nat) ↦ ec53842_1252_1_728 (ec53842_1252_1_12272 s) ec53842_1252_1_3129

@[reducible] noncomputable def ec53842_1252_1_12518 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4835703278458516699086896028) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278458516699086896028) (nat_lit 1)) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4835703278458516699086896028) (nat_lit 1) (ec53842_1252_1_11852 s) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4835703278458516699086896028))

@[reducible] noncomputable def ec53842_1252_1_12521 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) (nat_lit 1)) :=
  fun (s : Nat) ↦ ec53842_1252_1_141 (ec53842_1252_1_12093 s) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 24))

@[reducible] noncomputable def ec53842_1252_1_12523 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) ec53842_1252_1_769) :=
  fun (d : Nat) ↦ ec53842_1252_1_11762 d (ec53842_1252_1_12176 d)

@[reducible] noncomputable def ec53842_1252_1_12527 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec53842_1252_1_647) :=
  fun (d : Nat) ↦ ec53842_1252_1_1143 (ec53842_1252_1_239 d) (ec53842_1252_1_12148 d)

@[reducible] noncomputable def ec53842_1252_1_12528 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 136) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 136) (nat_lit 1)) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 136) (nat_lit 1) (ec53842_1252_1_11921 s) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 136))

@[reducible] noncomputable def ec53842_1252_1_12530 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2901421967075110019452115606000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2901421967075110019452115606000) ec53842_1252_1_768) :=
  fun (s : Nat) ↦ ec53842_1252_1_3770 (ec53842_1252_1_12456 s)

@[reducible] noncomputable def ec53842_1252_1_12531 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2369494606444673182552559486000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2369494606444673182552559486000) ec53842_1252_1_1296) :=
  fun (s : Nat) ↦ ec53842_1252_1_1709 ec53842_1252_1_3009 (ec53842_1252_1_12307 s)

@[reducible] noncomputable def ec53842_1252_1_12533 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (d : Nat) ↦ ec53842_1252_1_639 (ec53842_1252_1_12454 d)

@[reducible] noncomputable def ec53842_1252_1_12534 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32) (nat_lit 1)) :=
  fun (s : Nat) ↦ ec53842_1252_1_16 (ec53842_1252_1_12080 s) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 32))

@[reducible] noncomputable def ec53842_1252_1_12541 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  fun (d : Nat) ↦ ec53842_1252_1_225 (ec53842_1252_1_12212 d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

@[reducible] noncomputable def ec53842_1252_1_12542 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec53842_1252_1_69) :=
  fun (s : Nat) ↦ ec53842_1252_1_2005 (ec53842_1252_1_12395 s)

@[reducible] noncomputable def ec53842_1252_1_12543 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1208925819614629174771719000800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1208925819614629174771719000800) ec53842_1252_1_119) :=
  fun (s : Nat) ↦ ec53842_1252_1_556 ec53842_1252_1_576 (ec53842_1252_1_12309 s)

@[reducible] noncomputable def ec53842_1252_1_12547 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 158456325028528675049646850148) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 158456325028528675049646850148) (nat_lit 1)) :=
  fun (d : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 158456325028528675049646850148) (nat_lit 1) (ec53842_1252_1_11906 d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 158456325028528675049646850148))

@[reducible] noncomputable def ec53842_1252_1_12549 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec53842_1252_1_464) :=
  fun (d : Nat) ↦ ec53842_1252_1_841 (ec53842_1252_1_239 d) (ec53842_1252_1_12191 d)

@[reducible] noncomputable def ec53842_1252_1_12550 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  fun (s : Nat) ↦ ec53842_1252_1_225 (ec53842_1252_1_12166 s) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

@[reducible] noncomputable def ec53842_1252_1_12553 :
    Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  fun (C c d : Nat) ↦ ec53842_1252_1_225 (ec53842_1252_1_12183 C c d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

@[reducible] noncomputable def ec53842_1252_1_12554 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) ec53842_1252_1_387) :=
  fun (s : Nat) ↦ ec53842_1252_1_766 ec53842_1252_1_927 (ec53842_1252_1_12319 s)

@[reducible] noncomputable def ec53842_1252_1_12558 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2901421967075110019452115606000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2901421967075110019452115606000) ec53842_1252_1_1085) :=
  fun (s : Nat) ↦ ec53842_1252_1_1751 ec53842_1252_1_3009 (ec53842_1252_1_12259 s)

@[reducible] noncomputable def ec53842_1252_1_12561 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec53842_1252_1_519) :=
  fun (d : Nat) ↦ ec53842_1252_1_11756 d (ec53842_1252_1_12171 d)

@[reducible] noncomputable def ec53842_1252_1_12563 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec53842_1252_1_464) :=
  fun (d : Nat) ↦ ec53842_1252_1_2331 (ec53842_1252_1_12392 d)

@[reducible] noncomputable def ec53842_1252_1_12564 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (d : Nat) ↦ ec53842_1252_1_1684 (ec53842_1252_1_12431 d)

@[reducible] noncomputable def ec53842_1252_1_12582 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec53842_1252_1_62) :=
  fun (d : Nat) ↦ ec53842_1252_1_1940 (ec53842_1252_1_12541 d)

@[reducible] noncomputable def ec53842_1252_1_12584 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2369494606444673182552559486000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2369494606444673182552559486000) ec53842_1252_1_416) :=
  fun (s : Nat) ↦ ec53842_1252_1_707 ec53842_1252_1_984 (ec53842_1252_1_12344 s)

@[reducible] noncomputable def ec53842_1252_1_12588 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 65970698190848) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 65970698190848) ec53842_1252_1_103) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 65970698190848) ec53842_1252_1_103 (ec53842_1252_1_12221 s) ec53842_1252_1_1389

@[reducible] noncomputable def ec53842_1252_1_12592 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 26596368031521841844977711600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26596368031521841844977711600) ec53842_1252_1_215) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 26596368031521841844977711600) ec53842_1252_1_215 (ec53842_1252_1_12086 s) ec53842_1252_1_1451

@[reducible] noncomputable def ec53842_1252_1_12593 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) ec53842_1252_1_769) :=
  fun (d : Nat) ↦ ec53842_1252_1_11762 d (ec53842_1252_1_12315 d)

@[reducible] noncomputable def ec53842_1252_1_12595 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1006633444) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1006633444) ec53842_1252_1_12) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1006633444) ec53842_1252_1_12 (ec53842_1252_1_12103 s) ec53842_1252_1_1381

@[reducible] noncomputable def ec53842_1252_1_12597 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4835703278458516699086877600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278458516699086877600) ec53842_1252_1_140) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4835703278458516699086877600) ec53842_1252_1_140 (ec53842_1252_1_12086 s) ec53842_1252_1_1516

@[reducible] noncomputable def ec53842_1252_1_12600 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec53842_1252_1_62) :=
  fun (C d : Nat) ↦ ec53842_1252_1_11788 d (ec53842_1252_1_12283 C d)

@[reducible] noncomputable def ec53842_1252_1_12602 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (d : Nat) ↦ ec53842_1252_1_1195 (ec53842_1252_1_12561 d)

@[reducible] noncomputable def ec53842_1252_1_12603 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2901421967075110019452115606000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2901421967075110019452115606000) ec53842_1252_1_554) :=
  fun (s : Nat) ↦ ec53842_1252_1_677 ec53842_1252_1_984 (ec53842_1252_1_12352 s)

@[reducible] noncomputable def ec53842_1252_1_12604 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 71229147757380897720100) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 71229147757380897720100) ec53842_1252_1_74) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 71229147757380897720100) ec53842_1252_1_74 (ec53842_1252_1_12175 s) ec53842_1252_1_1380

@[reducible] noncomputable def ec53842_1252_1_12606 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1080891692628018582728) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1080891692628018582728) ec53842_1252_1_82) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1080891692628018582728) ec53842_1252_1_82 (ec53842_1252_1_12182 s) ec53842_1252_1_1776

@[reducible] noncomputable def ec53842_1252_1_12607 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8388872) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8388872) ec53842_1252_1_698) :=
  fun (k : Nat) ↦ ec53842_1252_1_1244 (ec53842_1252_1_12400 k) ec53842_1252_1_5611

@[reducible] noncomputable def ec53842_1252_1_12609 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 332124457259796103210141292332005772000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 332124457259796103210141292332005772000) ec53842_1252_1_288) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 332124457259796103210141292332005772000) ec53842_1252_1_288 (ec53842_1252_1_12207 s) ec53842_1252_1_1788

@[reducible] noncomputable def ec53842_1252_1_12612 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec53842_1252_1_69) :=
  fun (d : Nat) ↦ ec53842_1252_1_1771 (ec53842_1252_1_12502 d)

@[reducible] noncomputable def ec53842_1252_1_12614 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec53842_1252_1_62 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec53842_1252_1_62) :=
  fun (s : Nat) ↦ ec53842_1252_1_539 (ec53842_1252_1_12512 s)

@[reducible] noncomputable def ec53842_1252_1_12617 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83888720) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83888720) ec53842_1252_1_715) :=
  fun (k : Nat) ↦ ec53842_1252_1_1003 (ec53842_1252_1_12414 k) ec53842_1252_1_5597

@[reducible] noncomputable def ec53842_1252_1_12618 :
    Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec53842_1252_1_62) :=
  fun (C c d : Nat) ↦ ec53842_1252_1_539 (ec53842_1252_1_344 c) (ec53842_1252_1_12283 C d)

@[reducible] noncomputable def ec53842_1252_1_12620 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 144587528025909649302696994808) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 144587528025909649302696994808) ec53842_1252_1_20) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 144587528025909649302696994808) ec53842_1252_1_20 (ec53842_1252_1_12175 s) ec53842_1252_1_1480

@[reducible] noncomputable def ec53842_1252_1_12623 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (d : Nat) ↦ ec53842_1252_1_1762 (ec53842_1252_1_12523 d)

@[reducible] noncomputable def ec53842_1252_1_12625 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4835703278458516699086896048) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278458516699086896048) ec53842_1252_1_157) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4835703278458516699086896048) ec53842_1252_1_157 (ec53842_1252_1_12088 s) ec53842_1252_1_1705

@[reducible] noncomputable def ec53842_1252_1_12628 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec53842_1252_1_647) :=
  fun (d : Nat) ↦ ec53842_1252_1_3768 (ec53842_1252_1_12563 d)

@[reducible] noncomputable def ec53842_1252_1_12630 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1208925819614629174771724000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1208925819614629174771724000) ec53842_1252_1_419) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1208925819614629174771724000) ec53842_1252_1_419 (ec53842_1252_1_12209 s) ec53842_1252_1_4364

@[reducible] noncomputable def ec53842_1252_1_12635 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83369143549551913809252967399098625141191480000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83369143549551913809252967399098625141191480000) ec53842_1252_1_105) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 83369143549551913809252967399098625141191480000) ec53842_1252_1_105 (ec53842_1252_1_12207 s) ec53842_1252_1_1503

@[reducible] noncomputable def ec53842_1252_1_12636 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) ec53842_1252_1_769) :=
  fun (d : Nat) ↦ ec53842_1252_1_1299 (ec53842_1252_1_11873 d) (ec53842_1252_1_12023 d)

@[reducible] noncomputable def ec53842_1252_1_12637 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (d : Nat) ↦ ec53842_1252_1_1285 (ec53842_1252_1_12549 d)

@[reducible] noncomputable def ec53842_1252_1_12638 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (d : Nat) ↦ ec53842_1252_1_1195 (ec53842_1252_1_12514 d)

@[reducible] noncomputable def ec53842_1252_1_12645 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20615485181679236) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20615485181679236) ec53842_1252_1_177) :=
  fun (s : Nat) ↦ ec53842_1252_1_1714 (ec53842_1252_1_12500 s)

@[reducible] noncomputable def ec53842_1252_1_12646 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec53842_1252_1_62) :=
  fun (C d : Nat) ↦ ec53842_1252_1_11977 C d (ec53842_1252_1_11961 d)

@[reducible] noncomputable def ec53842_1252_1_12649 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 549756076036) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 549756076036) ec53842_1252_1_217) :=
  fun (k : Nat) ↦ ec53842_1252_1_510 (ec53842_1252_1_12414 k) ec53842_1252_1_1744

@[reducible] noncomputable def ec53842_1252_1_12652 :
    Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40) ec53842_1252_1_130) :=
  fun (C c d : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40) ec53842_1252_1_130 (ec53842_1252_1_12183 C c d) ec53842_1252_1_1598

@[reducible] noncomputable def ec53842_1252_1_12661 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2535301200335566221169387691409408100) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2535301200335566221169387691409408100) (nat_lit 1)) :=
  fun (s : Nat) ↦ ec53842_1252_1_182 (ec53842_1252_1_12247 s) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2535301200335566221169387691409408100))

@[reducible] noncomputable def ec53842_1252_1_12666 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (d : Nat) ↦ ec53842_1252_1_1684 (ec53842_1252_1_12527 d)

@[reducible] noncomputable def ec53842_1252_1_12667 :
    (ι : Type) → Fintype ι → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 217780714829400616626524188132486102384640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 217780714829400616626524188132486102384640) ec53842_1252_1_1135) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 217780714829400616626524188132486102384640) ec53842_1252_1_1135 (ec53842_1252_1_11895 k) (ec53842_1252_1_11737 ι ec_h0)

@[reducible] noncomputable def ec53842_1252_1_12680 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 21778071482940056827133360095977692463108) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21778071482940056827133360095977692463108) ec53842_1252_1_432) :=
  fun (k d : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 21778071482940056827133360095977692463108) ec53842_1252_1_432 (ec53842_1252_1_12077 k d) ec53842_1252_1_3106

@[reducible] noncomputable def ec53842_1252_1_12686 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec53842_1252_1_519) :=
  fun (C d : Nat) ↦ ec53842_1252_1_11951 C d (ec53842_1252_1_11981 C d)

@[reducible] noncomputable def ec53842_1252_1_12701 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5270916573519783202004673083600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5270916573519783202004673083600) (nat_lit 1)) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5270916573519783202004673083600) (nat_lit 1) (ec53842_1252_1_12082 s) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5270916573519783202004673083600))

@[reducible] noncomputable def ec53842_1252_1_12702 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 34860391506276308510922768384786472) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 34860391506276308510922768384786472) ec53842_1252_1_209) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 34860391506276308510922768384786472) ec53842_1252_1_209 (ec53842_1252_1_12324 s) ec53842_1252_1_1463

@[reducible] noncomputable def ec53842_1252_1_12703 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) (nat_lit 1)) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 28) (nat_lit 1) (ec53842_1252_1_12153 s) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 28))

@[reducible] noncomputable def ec53842_1252_1_12704 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6247538564456075083043115016763868285252403200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6247538564456075083043115016763868285252403200) ec53842_1252_1_240) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6247538564456075083043115016763868285252403200) ec53842_1252_1_240 (ec53842_1252_1_12288 s) ec53842_1252_1_1504

@[reducible] noncomputable def ec53842_1252_1_12707 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 332124457259796103210141292332006181200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 332124457259796103210141292332006181200) ec53842_1252_1_274) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 332124457259796103210141292332006181200) ec53842_1252_1_274 (ec53842_1252_1_12247 s) ec53842_1252_1_1468

@[reducible] noncomputable def ec53842_1252_1_12710 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 580284393415022003355648484) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 580284393415022003355648484) (nat_lit 1)) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 580284393415022003355648484) (nat_lit 1) (ec53842_1252_1_12086 s) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 580284393415022003355648484))

@[reducible] noncomputable def ec53842_1252_1_12713 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1080891692628018462732) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1080891692628018462732) ec53842_1252_1_323) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1080891692628018462732) ec53842_1252_1_323 (ec53842_1252_1_12320 s) ec53842_1252_1_1368

@[reducible] noncomputable def ec53842_1252_1_12714 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec53842_1252_1_62) :=
  fun (s : Nat) ↦ ec53842_1252_1_539 (ec53842_1252_1_12000 s) (ec53842_1252_1_12008 s)

@[reducible] noncomputable def ec53842_1252_1_12720 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17430195753138154255461384170110996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17430195753138154255461384170110996) ec53842_1252_1_232) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17430195753138154255461384170110996) ec53842_1252_1_232 (ec53842_1252_1_12324 s) ec53842_1252_1_1612

@[reducible] noncomputable def ec53842_1252_1_12722 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec53842_1252_1_464) :=
  fun (d : Nat) ↦ ec53842_1252_1_2331 (ec53842_1252_1_12612 d)

@[reducible] noncomputable def ec53842_1252_1_12725 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (k : Nat) ↦ ec53842_1252_1_1619 (ec53842_1252_1_12617 k)

@[reducible] noncomputable def ec53842_1252_1_12728 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8388872) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8388872) (nat_lit 1)) :=
  fun (k : Nat) ↦ ec53842_1252_1_122 (ec53842_1252_1_12400 k) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8388872))

@[reducible] noncomputable def ec53842_1252_1_12730 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1208925819614629174771719000800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1208925819614629174771719000800) ec53842_1252_1_500) :=
  fun (s : Nat) ↦ ec53842_1252_1_721 ec53842_1252_1_2813 (ec53842_1252_1_12543 s)

@[reducible] noncomputable def ec53842_1252_1_12732 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 53192736063043683640934444004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 53192736063043683640934444004) (nat_lit 1)) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 53192736063043683640934444004) (nat_lit 1) (ec53842_1252_1_12082 s) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 53192736063043683640934444004))

@[reducible] noncomputable def ec53842_1252_1_12733 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 483570327845851669908689606400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 483570327845851669908689606400) (nat_lit 1)) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 483570327845851669908689606400) (nat_lit 1) (ec53842_1252_1_12082 s) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 483570327845851669908689606400))

@[reducible] noncomputable def ec53842_1252_1_12735 :
    (ι : Type) → Fintype ι → Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec53842_1252_1_62 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec53842_1252_1_62) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) ↦ ec53842_1252_1_539 (ec53842_1252_1_12613 ι ec_h0 C c d)

@[reducible] noncomputable def ec53842_1252_1_12736 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (d : Nat) ↦ ec53842_1252_1_1762 (ec53842_1252_1_12593 d)

@[reducible] noncomputable def ec53842_1252_1_12742 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec53842_1252_1_519) :=
  fun (d : Nat) ↦ ec53842_1252_1_684 (ec53842_1252_1_11873 d) (ec53842_1252_1_12081 d)

@[reducible] noncomputable def ec53842_1252_1_12746 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5802843934150220033556480120) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5802843934150220033556480120) (nat_lit 1)) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5802843934150220033556480120) (nat_lit 1) (ec53842_1252_1_12086 s) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5802843934150220033556480120))

@[reducible] noncomputable def ec53842_1252_1_12747 :
    (ι : Type) → Fintype ι → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10883591223599295816002223550863929053282304) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10883591223599295816002223550863929053282304) ec53842_1252_1_489) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (c k : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 10883591223599295816002223550863929053282304) ec53842_1252_1_489 (ec53842_1252_1_11895 k) (ec53842_1252_1_11833 ι ec_h0 c)

@[reducible] noncomputable def ec53842_1252_1_12748 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 104) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 104) ec53842_1252_1_267) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 104) ec53842_1252_1_267 (ec53842_1252_1_12272 s) ec53842_1252_1_1956

@[reducible] noncomputable def ec53842_1252_1_12751 :
    (ι : Type) → Fintype ι → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec53842_1252_1_62) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d : Nat) ↦ ec53842_1252_1_539 (ec53842_1252_1_11999 ι ec_h0 d) (ec53842_1252_1_11961 d)

@[reducible] noncomputable def ec53842_1252_1_12753 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (d : Nat) ↦ ec53842_1252_1_1762 (ec53842_1252_1_12636 d)

@[reducible] noncomputable def ec53842_1252_1_12760 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2535301200335566221169387691409408100) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2535301200335566221169387691409408100) ec53842_1252_1_195) :=
  fun (s : Nat) ↦ ec53842_1252_1_427 ec53842_1252_1_576 (ec53842_1252_1_12510 s)

@[reducible] noncomputable def ec53842_1252_1_12762 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2535301200335566221169387690360832100) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2535301200335566221169387690360832100) (nat_lit 1)) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2535301200335566221169387690360832100) (nat_lit 1) (ec53842_1252_1_12207 s) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2535301200335566221169387690360832100))

@[reducible] noncomputable def ec53842_1252_1_12764 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 190147590034234410059578714750996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 190147590034234410059578714750996) ec53842_1252_1_145) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 190147590034234410059578714750996) ec53842_1252_1_145 (ec53842_1252_1_12277 s) ec53842_1252_1_1449

@[reducible] noncomputable def ec53842_1252_1_12766 :
    (ι : Type) → Fintype ι → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 653336699970331114869681998042718005170274304) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 653336699970331114869681998042718005170274304) ec53842_1252_1_495) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (c k : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 653336699970331114869681998042718005170274304) ec53842_1252_1_495 (ec53842_1252_1_11895 k) (ec53842_1252_1_11814 ι ec_h0 c)

@[reducible] noncomputable def ec53842_1252_1_12768 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec53842_1252_1_519) :=
  fun (d : Nat) ↦ ec53842_1252_1_3590 (ec53842_1252_1_12582 d)

@[reducible] noncomputable def ec53842_1252_1_12773 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1951035452224365405039452209157621699911154500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1951035452224365405039452209157621699911154500) ec53842_1252_1_171) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1951035452224365405039452209157621699911154500) ec53842_1252_1_171 (ec53842_1252_1_12288 s) ec53842_1252_1_1379

@[reducible] noncomputable def ec53842_1252_1_12777 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20615485181679236) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20615485181679236) ec53842_1252_1_529) :=
  fun (s : Nat) ↦ ec53842_1252_1_3378 (ec53842_1252_1_12645 s)

@[reducible] noncomputable def ec53842_1252_1_12778 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 950737949639244690543631748020317560) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 950737949639244690543631748020317560) (nat_lit 1)) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 950737949639244690543631748020317560) (nat_lit 1) (ec53842_1252_1_12207 s) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 950737949639244690543631748020317560))

@[reducible] noncomputable def ec53842_1252_1_12782 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (C d : Nat) ↦ ec53842_1252_1_1195 (ec53842_1252_1_12686 C d)

@[reducible] noncomputable def ec53842_1252_1_12784 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (d : Nat) ↦ ec53842_1252_1_1684 (ec53842_1252_1_12628 d)

@[reducible] noncomputable def ec53842_1252_1_12785 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (k : Nat) ↦ ec53842_1252_1_1479 (ec53842_1252_1_12607 k)

@[reducible] noncomputable def ec53842_1252_1_12786 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2369494606444673182552559486000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2369494606444673182552559486000) ec53842_1252_1_834) :=
  fun (s : Nat) ↦ ec53842_1252_1_3765 (ec53842_1252_1_12584 s)

@[reducible] noncomputable def ec53842_1252_1_12789 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 52612451669628661686064993776) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 52612451669628661686064993776) (nat_lit 1)) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 52612451669628661686064993776) (nat_lit 1) (ec53842_1252_1_12199 s) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 52612451669628661686064993776))

@[reducible] noncomputable def ec53842_1252_1_12791 :
    (ι : Type) → Fintype ι → Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec53842_1252_1_519 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec53842_1252_1_519) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) ↦ ec53842_1252_1_684 (ec53842_1252_1_12613 ι ec_h0 C c d)

@[reducible] noncomputable def ec53842_1252_1_12795 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83888720) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83888720) (nat_lit 1)) :=
  fun (k : Nat) ↦ ec53842_1252_1_97 (ec53842_1252_1_12414 k) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 83888720))

@[reducible] noncomputable def ec53842_1252_1_12800 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 380295180068468820119157474066472) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 380295180068468820119157474066472) ec53842_1252_1_87) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 380295180068468820119157474066472) ec53842_1252_1_87 (ec53842_1252_1_12277 s) ec53842_1252_1_1520

@[reducible] noncomputable def ec53842_1252_1_12801 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 531927360630436836409344000120) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 531927360630436836409344000120) (nat_lit 1)) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 531927360630436836409344000120) (nat_lit 1) (ec53842_1252_1_12082 s) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 531927360630436836409344000120))

@[reducible] noncomputable def ec53842_1252_1_12802 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 190658605344196358897279427811492541235300) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 190658605344196358897279427811492541235300) ec53842_1252_1_76) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 190658605344196358897279427811492541235300) ec53842_1252_1_76 (ec53842_1252_1_12288 s) ec53842_1252_1_1692

@[reducible] noncomputable def ec53842_1252_1_12803 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) ec53842_1252_1_731) :=
  fun (d : Nat) ↦ ec53842_1252_1_1118 (ec53842_1252_1_239 d) (ec53842_1252_1_12368 d)

@[reducible] noncomputable def ec53842_1252_1_12806 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2535301200335566221169387690465689700) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2535301200335566221169387690465689700) (nat_lit 1)) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2535301200335566221169387690465689700) (nat_lit 1) (ec53842_1252_1_12207 s) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2535301200335566221169387690465689700))

@[reducible] noncomputable def ec53842_1252_1_12807 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec53842_1252_1_519) :=
  fun (d : Nat) ↦ ec53842_1252_1_11756 d (ec53842_1252_1_12437 d)

@[reducible] noncomputable def ec53842_1252_1_12819 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83888720) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83888720) ec53842_1252_1_315) :=
  fun (k : Nat) ↦ ec53842_1252_1_1394 (ec53842_1252_1_12795 k)

@[reducible] noncomputable def ec53842_1252_1_12822 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2176066475306332514589087402000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2176066475306332514589087402000) ec53842_1252_1_362) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2176066475306332514589087402000) ec53842_1252_1_362 (ec53842_1252_1_12411 s) ec53842_1252_1_4368

@[reducible] noncomputable def ec53842_1252_1_12823 :
    (ι : Type) → Fintype ι → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec53842_1252_1_519) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d : Nat) ↦ ec53842_1252_1_684 (ec53842_1252_1_11999 ι ec_h0 d) (ec53842_1252_1_12170 ι ec_h0 d)

@[reducible] noncomputable def ec53842_1252_1_12827 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (d : Nat) ↦ ec53842_1252_1_1195 (ec53842_1252_1_12768 d)

@[reducible] noncomputable def ec53842_1252_1_12828 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36229129437284) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36229129437284) ec53842_1252_1_235) :=
  fun (k : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 36229129437284) ec53842_1252_1_235 (ec53842_1252_1_12414 k) ec53842_1252_1_1448

@[reducible] noncomputable def ec53842_1252_1_12833 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20615485181679236) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20615485181679236) ec53842_1252_1_807) :=
  fun (s : Nat) ↦ ec53842_1252_1_4667 (ec53842_1252_1_12777 s)

@[reducible] noncomputable def ec53842_1252_1_12836 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec53842_1252_1_519) :=
  fun (C d : Nat) ↦ ec53842_1252_1_11951 C d (ec53842_1252_1_12318 C d)

@[reducible] noncomputable def ec53842_1252_1_12848 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (d : Nat) ↦ ec53842_1252_1_1195 (ec53842_1252_1_12807 d)

@[reducible] noncomputable def ec53842_1252_1_12852 :
    (ι : Type) → Fintype ι → Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2140871539058939821703489597506278540679053312) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2140871539058939821703489597506278540679053312) ec53842_1252_1_1059) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2140871539058939821703489597506278540679053312) ec53842_1252_1_1059 (ec53842_1252_1_11842 k) (ec53842_1252_1_11957 ι ec_h0 C c)

@[reducible] noncomputable def ec53842_1252_1_12856 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 87150978765690771357622953620276300) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 87150978765690771357622953620276300) ec53842_1252_1_788) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 87150978765690771357622953620276300) ec53842_1252_1_788 (ec53842_1252_1_12411 s) ec53842_1252_1_5616

@[reducible] noncomputable def ec53842_1252_1_12858 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4792181948952390048795074340884) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4792181948952390048795074340884) (nat_lit 1)) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4792181948952390048795074340884) (nat_lit 1) (ec53842_1252_1_12247 s) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4792181948952390048795074340884))

@[reducible] noncomputable def ec53842_1252_1_12863 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 33849922949209616893608014800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 33849922949209616893608014800) ec53842_1252_1_720) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 33849922949209616893608014800) ec53842_1252_1_720 (ec53842_1252_1_12458 s) ec53842_1252_1_5615

@[reducible] noncomputable def ec53842_1252_1_12865 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec53842_1252_1_519) :=
  fun (C d : Nat) ↦ ec53842_1252_1_1663 C (ec53842_1252_1_12600 C d)

@[reducible] noncomputable def ec53842_1252_1_12867 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3486039150627630854305293009280) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3486039150627630854305293009280) ec53842_1252_1_804) :=
  fun (k d : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3486039150627630854305293009280) ec53842_1252_1_804 (ec53842_1252_1_12376 k d) ec53842_1252_1_5600

@[reducible] noncomputable def ec53842_1252_1_12875 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec53842_1252_1_647) :=
  fun (d : Nat) ↦ ec53842_1252_1_3768 (ec53842_1252_1_12722 d)

@[reducible] noncomputable def ec53842_1252_1_12876 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec53842_1252_1_519) :=
  fun (C d : Nat) ↦ ec53842_1252_1_1663 C (ec53842_1252_1_12646 C d)

@[reducible] noncomputable def ec53842_1252_1_12880 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3486039150627630854304923914368) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3486039150627630854304923914368) ec53842_1252_1_724) :=
  fun (k d : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3486039150627630854304923914368) ec53842_1252_1_724 (ec53842_1252_1_12376 k d) ec53842_1252_1_5586

@[reducible] noncomputable def ec53842_1252_1_12882 :
    (ι : Type) → Fintype ι → Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec53842_1252_1_62) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) ↦ ec53842_1252_1_1538 ι ec_h0 (ec53842_1252_1_12553 C c d)

@[reducible] noncomputable def ec53842_1252_1_12885 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec53842_1252_1_519) :=
  fun (C d : Nat) ↦ ec53842_1252_1_11756 d (ec53842_1252_1_12513 C d)

@[reducible] noncomputable def ec53842_1252_1_12889 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (s : Nat) ↦ ec53842_1252_1_771 (ec53842_1252_1_12714 s)

@[reducible] noncomputable def ec53842_1252_1_12894 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (d : Nat) ↦ ec53842_1252_1_1195 (ec53842_1252_1_12742 d)

@[reducible] noncomputable def ec53842_1252_1_12896 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14458752802590964930269699481200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14458752802590964930269699481200) ec53842_1252_1_745) :=
  fun (s : Nat) ↦ ec53842_1252_1_1215 (ec53842_1252_1_11878 s) (ec53842_1252_1_12349 s)

@[reducible] noncomputable def ec53842_1252_1_12898 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (d : Nat) ↦ ec53842_1252_1_1684 (ec53842_1252_1_12875 d)

@[reducible] noncomputable def ec53842_1252_1_12901 :
    (ι : Type) → Fintype ι → Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4) (nat_lit 1)) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) ↦ ec53842_1252_1_293 (ec53842_1252_1_12613 ι ec_h0 C c d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4))

@[reducible] noncomputable def ec53842_1252_1_12904 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5528191440) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5528191440) (nat_lit 1)) :=
  fun (k : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5528191440) (nat_lit 1) (ec53842_1252_1_12414 k) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5528191440))

@[reducible] noncomputable def ec53842_1252_1_12909 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4835703278458516699086852) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278458516699086852) ec53842_1252_1_404) :=
  fun (k : Nat) ↦ ec53842_1252_1_786 (ec53842_1252_1_12169 k) (ec53842_1252_1_12168 k)

@[reducible] noncomputable def ec53842_1252_1_12916 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 549756076036) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 549756076036) ec53842_1252_1_549) :=
  fun (k : Nat) ↦ ec53842_1252_1_820 (ec53842_1252_1_12130 k) (ec53842_1252_1_12100 k)

@[reducible] noncomputable def ec53842_1252_1_12918 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (C d : Nat) ↦ ec53842_1252_1_1195 (ec53842_1252_1_12885 C d)

@[reducible] noncomputable def ec53842_1252_1_12922 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (C d : Nat) ↦ ec53842_1252_1_1195 (ec53842_1252_1_12836 C d)

@[reducible] noncomputable def ec53842_1252_1_12923 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32047368) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32047368) (nat_lit 1)) :=
  fun (k : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 32047368) (nat_lit 1) (ec53842_1252_1_12400 k) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 32047368))

@[reducible] noncomputable def ec53842_1252_1_12929 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (C d : Nat) ↦ ec53842_1252_1_1195 (ec53842_1252_1_12865 C d)

@[reducible] noncomputable def ec53842_1252_1_12930 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 531927360630436836409344000052) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 531927360630436836409344000052) ec53842_1252_1_298) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 531927360630436836409344000052) ec53842_1252_1_298 (ec53842_1252_1_12537 s) ec53842_1252_1_1623

@[reducible] noncomputable def ec53842_1252_1_12933 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4835703278458516699086852) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278458516699086852) ec53842_1252_1_404) :=
  fun (k : Nat) ↦ ec53842_1252_1_786 (ec53842_1252_1_12130 k) (ec53842_1252_1_12084 k)

@[reducible] noncomputable def ec53842_1252_1_12934 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 316907814353778891874657632272) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 316907814353778891874657632272) ec53842_1252_1_279) :=
  fun (k d : Nat) ↦ ec53842_1252_1_555 (ec53842_1252_1_12769 k d) ec53842_1252_1_1487

@[reducible] noncomputable def ec53842_1252_1_12936 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4718596) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4718596) ec53842_1252_1_492) :=
  fun (s : Nat) ↦ ec53842_1252_1_12333 s (ec53842_1252_1_12181 s)

@[reducible] noncomputable def ec53842_1252_1_12937 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 120892581961462917480172400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 120892581961462917480172400) ec53842_1252_1_400) :=
  fun (s : Nat) ↦ ec53842_1252_1_650 (ec53842_1252_1_11878 s) (ec53842_1252_1_12432 s)

@[reducible] noncomputable def ec53842_1252_1_12940 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (C d : Nat) ↦ ec53842_1252_1_1195 (ec53842_1252_1_12876 C d)

@[reducible] noncomputable def ec53842_1252_1_12948 :
    (ι : Type) → Fintype ι → Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) (nat_lit 1)) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) ↦ ec53842_1252_1_141 (ec53842_1252_1_12613 ι ec_h0 C c d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 24))

@[reducible] noncomputable def ec53842_1252_1_12950 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 316912650057057350099298156548) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 316912650057057350099298156548) ec53842_1252_1_167) :=
  fun (k d : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 316912650057057350099298156548) ec53842_1252_1_167 (ec53842_1252_1_12481 k d) ec53842_1252_1_1476

@[reducible] noncomputable def ec53842_1252_1_12959 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4835703278458516699086896028) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278458516699086896028) ec53842_1252_1_7) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4835703278458516699086896028) ec53842_1252_1_7 ec53842_1252_1_576 (ec53842_1252_1_12518 s)

@[reducible] noncomputable def ec53842_1252_1_12964 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3310089766545638466850400064921246918579400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3310089766545638466850400064921246918579400) ec53842_1252_1_1015) :=
  fun (k s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3310089766545638466850400064921246918579400) ec53842_1252_1_1015 (ec53842_1252_1_11872 s) (ec53842_1252_1_12184 k)

@[reducible] noncomputable def ec53842_1252_1_12965 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1773580496000225252146077836982722630556514133200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_638) :=
  fun (k s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_638 (ec53842_1252_1_11907 s) (ec53842_1252_1_12111 k)

@[reducible] noncomputable def ec53842_1252_1_12966 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8388872) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8388872) ec53842_1252_1_144) :=
  fun (k : Nat) ↦ ec53842_1252_1_397 ec53842_1252_1_576 (ec53842_1252_1_12728 k)

@[reducible] noncomputable def ec53842_1252_1_12968 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 158456325028528675049646850148) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 158456325028528675049646850148) ec53842_1252_1_129) :=
  fun (d : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 158456325028528675049646850148) ec53842_1252_1_129 ec53842_1252_1_576 (ec53842_1252_1_12547 d)

@[reducible] noncomputable def ec53842_1252_1_12969 :
    (ι : Type) → Fintype ι → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d : Nat) ↦ ec53842_1252_1_1195 (ec53842_1252_1_12823 ι ec_h0 d)

@[reducible] noncomputable def ec53842_1252_1_12972 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1208925819614629174771719000800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1208925819614629174771719000800) ec53842_1252_1_632) :=
  fun (s : Nat) ↦ ec53842_1252_1_1088 (ec53842_1252_1_11878 s) (ec53842_1252_1_12449 s)

@[reducible] noncomputable def ec53842_1252_1_12984 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83888720) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83888720) ec53842_1252_1_406) :=
  fun (k : Nat) ↦ ec53842_1252_1_2304 (ec53842_1252_1_12819 k)

@[reducible] noncomputable def ec53842_1252_1_12985 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 552812744) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 552812744) (nat_lit 1)) :=
  fun (k : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 552812744) (nat_lit 1) (ec53842_1252_1_12414 k) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 552812744))

@[reducible] noncomputable def ec53842_1252_1_12988 :
    (ι : Type) → Fintype ι → Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) ↦ ec53842_1252_1_225 (ec53842_1252_1_12613 ι ec_h0 C c d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

@[reducible] noncomputable def ec53842_1252_1_12990 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5802843934150220033556480052) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5802843934150220033556480052) ec53842_1252_1_8) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5802843934150220033556480052) ec53842_1252_1_8 (ec53842_1252_1_12529 s) ec53842_1252_1_1695

@[reducible] noncomputable def ec53842_1252_1_12992 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4456456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) ec53842_1252_1_353) :=
  fun (s : Nat) ↦ ec53842_1252_1_716 (ec53842_1252_1_12221 s) (ec53842_1252_1_12076 s)

@[reducible] noncomputable def ec53842_1252_1_13008 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) ec53842_1252_1_159) :=
  fun (d : Nat) ↦ ec53842_1252_1_523 (ec53842_1252_1_12129 d) (ec53842_1252_1_12242 d)

@[reducible] noncomputable def ec53842_1252_1_13016 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 190147590034234410059578714750996) ec53842_1252_1_463 (ec53842_1252_1_12764 s)

@[reducible] noncomputable def ec53842_1252_1_13019 :
    (ι : Type) → Fintype ι → Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) ↦ ec53842_1252_1_553 (ec53842_1252_1_12901 ι ec_h0 C c d)

@[reducible] noncomputable def ec53842_1252_1_13022 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 316907814353778891874657632272) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 316907814353778891874657632272) ec53842_1252_1_395) :=
  fun (k d : Nat) ↦ ec53842_1252_1_2155 (ec53842_1252_1_12934 k d)

@[reducible] noncomputable def ec53842_1252_1_13024 :
    (ι : Type) → Fintype ι → Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec53842_1252_1_62) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) ↦ ec53842_1252_1_12735 ι ec_h0 C c d (ec53842_1252_1_11725 ι ec_h0)

@[reducible] noncomputable def ec53842_1252_1_13027 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83369143549551913809252967399098625141191480000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83369143549551913809252967399098625141191480000) ec53842_1252_1_367) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 83369143549551913809252967399098625141191480000) ec53842_1252_1_367 ec53842_1252_1_984 (ec53842_1252_1_12635 s)

@[reducible] noncomputable def ec53842_1252_1_13030 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (s : Nat) ↦ ec53842_1252_1_1026 (ec53842_1252_1_12992 s)

@[reducible] noncomputable def ec53842_1252_1_13035 :
    (ι : Type) → Fintype ι → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec53842_1252_1_519) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d : Nat) ↦ ec53842_1252_1_11719 ι ec_h0 (ec53842_1252_1_12751 ι ec_h0 d)

@[reducible] noncomputable def ec53842_1252_1_13039 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (s : Nat) ↦ ec53842_1252_1_1078 (ec53842_1252_1_12936 s)

@[reducible] noncomputable def ec53842_1252_1_13041 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (k : Nat) ↦ ec53842_1252_1_1174 (ec53842_1252_1_12909 k)

@[reducible] noncomputable def ec53842_1252_1_13046 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (k : Nat) ↦ ec53842_1252_1_1092 (ec53842_1252_1_12916 k)

@[reducible] noncomputable def ec53842_1252_1_13049 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 26596368031521841844977711600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26596368031521841844977711600) ec53842_1252_1_534) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 26596368031521841844977711600) ec53842_1252_1_534 ec53842_1252_1_984 (ec53842_1252_1_12592 s)

@[reducible] noncomputable def ec53842_1252_1_13051 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 11968365614184828830239969700) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11968365614184828830239969700) ec53842_1252_1_694) :=
  fun (s : Nat) ↦ ec53842_1252_1_1203 (ec53842_1252_1_12209 s) (ec53842_1252_1_12331 s)

@[reducible] noncomputable def ec53842_1252_1_13055 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 332124457259796103210141292332005772000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 332124457259796103210141292332005772000) ec53842_1252_1_544) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 332124457259796103210141292332005772000) ec53842_1252_1_544 ec53842_1252_1_984 (ec53842_1252_1_12609 s)

@[reducible] noncomputable def ec53842_1252_1_13061 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 24) ec53842_1252_1_1033 (ec53842_1252_1_12803 d)

@[reducible] noncomputable def ec53842_1252_1_13070 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10128528054038388995581923219210440) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10128528054038388995581923219210440) ec53842_1252_1_92) :=
  fun (c s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 10128528054038388995581923219210440) ec53842_1252_1_92 (ec53842_1252_1_12642 c s) ec53842_1252_1_1785

@[reducible] noncomputable def ec53842_1252_1_13071 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (k : Nat) ↦ ec53842_1252_1_1174 (ec53842_1252_1_12933 k)

@[reducible] noncomputable def ec53842_1252_1_13075 :
    Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec53842_1252_1_62) :=
  fun (C c d : Nat) ↦ ec53842_1252_1_11977 C d (ec53842_1252_1_12553 C c d)

@[reducible] noncomputable def ec53842_1252_1_13076 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 126752383275035493939602143762186440) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 126752383275035493939602143762186440) ec53842_1252_1_186) :=
  fun (c s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 126752383275035493939602143762186440) ec53842_1252_1_186 (ec53842_1252_1_12659 c s) ec53842_1252_1_1749

@[reducible] noncomputable def ec53842_1252_1_13079 :
    (ι : Type) → Fintype ι → Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5444517870734991237192767348376622333972) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5444517870734991237192767348376622333972) ec53842_1252_1_690) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5444517870734991237192767348376622333972) ec53842_1252_1_690 (ec53842_1252_1_12613 ι ec_h0 C c d) ec53842_1252_1_5591

@[reducible] noncomputable def ec53842_1252_1_13089 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) ec53842_1252_1_159) :=
  fun (s : Nat) ↦ ec53842_1252_1_523 (ec53842_1252_1_11835 s) (ec53842_1252_1_12521 s)

@[reducible] noncomputable def ec53842_1252_1_13102 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83888720) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83888720) ec53842_1252_1_715) :=
  fun (k : Nat) ↦ ec53842_1252_1_3762 (ec53842_1252_1_12984 k)

@[reducible] noncomputable def ec53842_1252_1_13103 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4835703278458516699086877600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278458516699086877600) ec53842_1252_1_359) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4835703278458516699086877600) ec53842_1252_1_359 ec53842_1252_1_984 (ec53842_1252_1_12597 s)

@[reducible] noncomputable def ec53842_1252_1_13106 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 120892581961462917480172400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 120892581961462917480172400) ec53842_1252_1_824) :=
  fun (s : Nat) ↦ ec53842_1252_1_3764 (ec53842_1252_1_12937 s)

@[reducible] noncomputable def ec53842_1252_1_13109 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17430195753138154255461384170110996) ec53842_1252_1_389 (ec53842_1252_1_12720 s)

@[reducible] noncomputable def ec53842_1252_1_13113 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec53842_1252_1_519) :=
  fun (s : Nat) ↦ ec53842_1252_1_684 (ec53842_1252_1_11948 s) (ec53842_1252_1_12487 s)

@[reducible] noncomputable def ec53842_1252_1_13114 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2535301200335566221169387690465689700) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2535301200335566221169387690465689700) ec53842_1252_1_322) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2535301200335566221169387690465689700) ec53842_1252_1_322 ec53842_1252_1_576 (ec53842_1252_1_12806 s)

@[reducible] noncomputable def ec53842_1252_1_13116 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 190658605344196358897279427811492541235300) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 190658605344196358897279427811492541235300) ec53842_1252_1_357) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 190658605344196358897279427811492541235300) ec53842_1252_1_357 ec53842_1252_1_2813 (ec53842_1252_1_12802 s)

@[reducible] noncomputable def ec53842_1252_1_13124 :
    (ι : Type) → Fintype ι → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d : Nat) ↦ ec53842_1252_1_1195 (ec53842_1252_1_13035 ι ec_h0 d)

@[reducible] noncomputable def ec53842_1252_1_13125 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 52612451669628661686064993776) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 52612451669628661686064993776) ec53842_1252_1_27) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 52612451669628661686064993776) ec53842_1252_1_27 ec53842_1252_1_576 (ec53842_1252_1_12789 s)

@[reducible] noncomputable def ec53842_1252_1_13127 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1951035452224365405039452209157621699911154500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1951035452224365405039452209157621699911154500) ec53842_1252_1_460) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1951035452224365405039452209157621699911154500) ec53842_1252_1_460 ec53842_1252_1_2813 (ec53842_1252_1_12773 s)

@[reducible] noncomputable def ec53842_1252_1_13131 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 53192736063043683640934444004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 53192736063043683640934444004) ec53842_1252_1_210) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 53192736063043683640934444004) ec53842_1252_1_210 ec53842_1252_1_576 (ec53842_1252_1_12732 s)

@[reducible] noncomputable def ec53842_1252_1_13132 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 332124457259796103210141292332006181200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 332124457259796103210141292332006181200) ec53842_1252_1_398) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 332124457259796103210141292332006181200) ec53842_1252_1_398 ec53842_1252_1_984 (ec53842_1252_1_12707 s)

@[reducible] noncomputable def ec53842_1252_1_13134 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 169249614746048084468043740) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 169249614746048084468043740) ec53842_1252_1_827) :=
  fun (k s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 169249614746048084468043740) ec53842_1252_1_827 (ec53842_1252_1_11878 s) (ec53842_1252_1_12433 k)

@[reducible] noncomputable def ec53842_1252_1_13135 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5270916573519783202004673083600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5270916573519783202004673083600) ec53842_1252_1_9) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5270916573519783202004673083600) ec53842_1252_1_9 ec53842_1252_1_576 (ec53842_1252_1_12701 s)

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

end Engine

end OAI.NumberTheory.Transcendence.LoopD
end


