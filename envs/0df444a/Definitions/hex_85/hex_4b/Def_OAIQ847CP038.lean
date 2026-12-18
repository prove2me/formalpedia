-- Prove2me | Definitions.hex_85.hex_4b.Def_OAIQ847CP038
-- name    : OAIQ847CP038
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-17T22:35:23.859253+00:00
-- url     : https://prove2.me/theorems/854bcf54-7ad2-55b0-be85-d07cee18a339
-- title:
--   Definitions bundle OAIQ847CP038 of the split of OpenAI, Curve-period approximation and subspace results (openai/math family 382, Lean-only)
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.Transcendence.CurvePeriods.irrationality_exponent`, `OAI.NumberTheory.Transcendence.CurvePeriods.polynomial_approximation`, `OAI.NumberTheory.Transcendence.CurvePeriods.simultaneous_approximation`, `OAI.NumberTheory.Transcendence.CurvePeriods.projective_subspace`, `OAI.NumberTheory.Transcendence.CurvePeriods.integer_subspace`, `OAI.NumberTheory.Transcendence.CurvePeriods.PiApproximation.polynomial_approximation` and `OAI.NumberTheory.Transcendence.CurvePeriods.PiApproximation.simultaneous_approximation`, carved from OpenAI's openai/math development (OpenAI, *Curve-period approximation and subspace results (openai/math family 382, Lean-only)*, OpenAI Math Release, December 12, 2026, result family 382, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 29 declarations of OpenAI's Lean: 29 definitions. The definitions and types are `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_2201`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_2252`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_2424`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_2456`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_2571`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_2577`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_2583`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_2600`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_2603`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_2623`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_2636`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_2658`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_2701`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_2783`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_2804`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_2922`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_3494`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_3986`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_4051`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_4328`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_4481`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_4800`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_6176`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_6745`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_6867`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_7386`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_7875`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_8004`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_9978`.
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

@[reducible] noncomputable def ec53842_1252_1_2201 :
    Nat :=
  ec53842_1252_1_1312 ec53842_1252_1_356

@[reducible] noncomputable def ec53842_1252_1_2252 :
    Nat :=
  ec53842_1252_1_1316 ec53842_1252_1_356

@[reducible] noncomputable def ec53842_1252_1_2424 :
    Nat :=
  ec53842_1252_1_1316 ec53842_1252_1_823

@[reducible] noncomputable def ec53842_1252_1_2456 :
    Nat :=
  ec53842_1252_1_1312 ec53842_1252_1_823

@[reducible] noncomputable def ec53842_1252_1_2571 :
    Nat :=
  Nat.mul (nat_lit 70) ec53842_1252_1_2494

@[reducible] noncomputable def ec53842_1252_1_2577 :
    Nat :=
  Nat.add ec53842_1252_1_1274 ec53842_1252_1_1179

@[reducible] noncomputable def ec53842_1252_1_2583 :
    Nat :=
  Nat.add ec53842_1252_1_1298 ec53842_1252_1_1267

@[reducible] noncomputable def ec53842_1252_1_2600 :
    Nat :=
  Nat.add ec53842_1252_1_1147 ec53842_1252_1_1049

@[reducible] noncomputable def ec53842_1252_1_2603 :
    Nat :=
  Nat.add ec53842_1252_1_1022 ec53842_1252_1_1144

@[reducible] noncomputable def ec53842_1252_1_2623 :
    Nat :=
  Nat.add ec53842_1252_1_1445 ec53842_1252_1_696

@[reducible] noncomputable def ec53842_1252_1_2636 :
    Nat :=
  Nat.add ec53842_1252_1_1188 ec53842_1252_1_1011

@[reducible] noncomputable def ec53842_1252_1_2658 :
    Nat :=
  Nat.add ec53842_1252_1_1367 ec53842_1252_1_741

@[reducible] noncomputable def ec53842_1252_1_2701 :
    Nat :=
  Nat.add (nat_lit 0) ec53842_1252_1_2494

@[reducible] noncomputable def ec53842_1252_1_2783 :
    Nat :=
  Nat.mul (nat_lit 100) ec53842_1252_1_2706

@[reducible] noncomputable def ec53842_1252_1_2804 :
    Nat :=
  Nat.add ec53842_1252_1_1139 ec53842_1252_1_1499

@[reducible] noncomputable def ec53842_1252_1_2922 :
    Nat :=
  ec53842_1252_1_117 ec53842_1252_1_2701

@[reducible] noncomputable def ec53842_1252_1_3494 :
    Nat :=
  Nat.add ec53842_1252_1_2461 ec53842_1252_1_1172

@[reducible] noncomputable def ec53842_1252_1_3986 :
    Nat :=
  Nat.add ec53842_1252_1_1808 ec53842_1252_1_2577

@[reducible] noncomputable def ec53842_1252_1_4051 :
    Nat :=
  Nat.add ec53842_1252_1_2201 ec53842_1252_1_2424

@[reducible] noncomputable def ec53842_1252_1_4328 :
    Nat :=
  ec53842_1252_1_248 ec53842_1252_1_4051

@[reducible] noncomputable def ec53842_1252_1_4481 :
    Nat :=
  Nat.mul (nat_lit 2) ec53842_1252_1_4319

@[reducible] noncomputable def ec53842_1252_1_4800 :
    Nat :=
  Nat.add ec53842_1252_1_2783 ec53842_1252_1_2571

@[reducible] noncomputable def ec53842_1252_1_6176 :
    Nat :=
  Nat.mul (nat_lit 3) ec53842_1252_1_6112

@[reducible] noncomputable def ec53842_1252_1_6745 :
    Nat :=
  ec53842_1252_1_3372 ec53842_1252_1_4908

@[reducible] noncomputable def ec53842_1252_1_6867 :
    Nat :=
  ec53842_1252_1_1 ec53842_1252_1_6745

@[reducible] noncomputable def ec53842_1252_1_7386 :
    Nat :=
  ec53842_1252_1_5172 ec53842_1252_1_4281

@[reducible] noncomputable def ec53842_1252_1_7875 :
    Nat :=
  Nat.add ec53842_1252_1_4800 ec53842_1252_1_5473

@[reducible] noncomputable def ec53842_1252_1_8004 :
    Nat :=
  Nat.add ec53842_1252_1_6867 ec53842_1252_1_2922

@[reducible] noncomputable def ec53842_1252_1_9978 :
    Nat :=
  Nat.add ec53842_1252_1_8004 ec53842_1252_1_7875

end Engine

end OAI.NumberTheory.Transcendence.LoopD
end


