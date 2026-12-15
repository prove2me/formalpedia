-- Prove2me | Definitions.hex_f0.hex_ca.Def_OAIQ840LP015
-- name    : OAIQ840LP015
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-15T14:39:08.300787+00:00
-- url     : https://prove2.me/theorems/f0caf37f-5603-5214-bc87-626d207af6dc
-- title:
--   Definitions bundle OAIQ840LP015 of the split of OpenAI, The conjectures of Leopoldt and Gross-Kuz'min
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.Transcendence.PadicLogarithms.algebraicIndependent_logarithms`, `OAI.NumberTheory.Transcendence.PadicLogarithms.logarithmRelationIdeal`, `OAI.NumberTheory.Transcendence.PadicLogarithms.logarithmMeasure`, `OAI.NumberTheory.Transcendence.PadicLogarithms.fourExponentials`, `OAI.NumberTheory.Transcendence.PadicLogarithms.leopoldt` and `OAI.NumberTheory.Transcendence.PadicLogarithms.grossKuzmin_localNormLog`, carved from OpenAI's openai/math development (OpenAI, *The conjectures of Leopoldt and Gross-Kuz'min*, OpenAI Math Release, December 11, 2026, result family 382, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 329 declarations of OpenAI's Lean: 329 definitions. The definitions and types are `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_20975`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_20976`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_20977`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_20978`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_20980`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_20981`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_20982`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_20983`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_20984`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_20986`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_20989`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_20990`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_20991`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_20992`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_20994`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_20995`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_20997`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_21009`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_21011`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_21015`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_21017`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_21019`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_21022`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_21033`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_21043`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_21044`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_21048`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_21051`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_21052`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_21062`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_21066`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_21067`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_21071`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_21082`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_21086`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_21096`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_21100`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_21101`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_21103`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_21104` and 289 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`Transcendence_MixedTate_LoopD_Scales`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/MixedTate/LoopD/Scales.lean).
--
--   **Imports.** It imports the bundles `OAIQ840LP013` and `OAIQ840LP014` of this split.
--
--   **Imported by** (directly, in this split): none.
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
import Definitions.hex_ac.hex_9f.Def_OAIQ840LP013
import Definitions.hex_7d.hex_43.Def_OAIQ840LP014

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

@[reducible] noncomputable def ec53842_1252_1_2128 :
    Nat :=
  ec53842_1252_1_1351 ec53842_1252_1_455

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

@[reducible] noncomputable def ec53842_1252_1_2159 :
    Nat :=
  Nat.mul (nat_lit 65536) ec53842_1252_1_2066

@[reducible] noncomputable def ec53842_1252_1_2176 :
    Nat :=
  Nat.mul (nat_lit 65536) ec53842_1252_1_1897

@[reducible] noncomputable def ec53842_1252_1_2179 :
    Nat :=
  Nat.mul (nat_lit 138203136) ec53842_1252_1_1995

@[reducible] noncomputable def ec53842_1252_1_2197 :
    Nat :=
  Nat.mul (nat_lit 7) ec53842_1252_1_1854

@[reducible] noncomputable def ec53842_1252_1_2199 :
    Nat :=
  ec53842_1252_1_1347 ec53842_1252_1_455

@[reducible] noncomputable def ec53842_1252_1_2201 :
    Nat :=
  ec53842_1252_1_1312 ec53842_1252_1_356

@[reducible] noncomputable def ec53842_1252_1_2207 :
    Nat :=
  ec53842_1252_1_1318 ec53842_1252_1_448

@[reducible] noncomputable def ec53842_1252_1_2214 :
    Nat :=
  Nat.mul (nat_lit 11000) ec53842_1252_1_1918

@[reducible] noncomputable def ec53842_1252_1_2216 :
    Nat :=
  Nat.mul (nat_lit 7) ec53842_1252_1_1842

@[reducible] noncomputable def ec53842_1252_1_2252 :
    Nat :=
  ec53842_1252_1_1316 ec53842_1252_1_356

@[reducible] noncomputable def ec53842_1252_1_2255 :
    Nat :=
  ec53842_1252_1_1350 ec53842_1252_1_407

@[reducible] noncomputable def ec53842_1252_1_2294 :
    Nat :=
  Nat.mul (nat_lit 65536) ec53842_1252_1_1902

@[reducible] noncomputable def ec53842_1252_1_2296 :
    Nat :=
  Nat.mul (nat_lit 128) ec53842_1252_1_2050

@[reducible] noncomputable def ec53842_1252_1_2303 :
    Nat :=
  ec53842_1252_1_1338 ec53842_1252_1_448

@[reducible] noncomputable def ec53842_1252_1_2309 :
    Nat :=
  Nat.mul (nat_lit 25) ec53842_1252_1_1865

@[reducible] noncomputable def ec53842_1252_1_2317 :
    Nat :=
  ec53842_1252_1_1334 ec53842_1252_1_407

@[reducible] noncomputable def ec53842_1252_1_2322 :
    Nat :=
  Nat.mul (nat_lit 120) ec53842_1252_1_2042

@[reducible] noncomputable def ec53842_1252_1_2323 :
    Nat :=
  Nat.mul (nat_lit 2) ec53842_1252_1_1867

@[reducible] noncomputable def ec53842_1252_1_2330 :
    Nat :=
  Nat.mul (nat_lit 10) ec53842_1252_1_1973

@[reducible] noncomputable def ec53842_1252_1_2335 :
    Nat :=
  Nat.mul (nat_lit 65536) ec53842_1252_1_1901

@[reducible] noncomputable def ec53842_1252_1_2365 :
    Nat :=
  ec53842_1252_1_1318 ec53842_1252_1_851

@[reducible] noncomputable def ec53842_1252_1_2383 :
    Nat :=
  ec53842_1252_1_1338 ec53842_1252_1_851

@[reducible] noncomputable def ec53842_1252_1_2419 :
    Nat :=
  ec53842_1252_1_1334 ec53842_1252_1_740

@[reducible] noncomputable def ec53842_1252_1_2424 :
    Nat :=
  ec53842_1252_1_1316 ec53842_1252_1_823

@[reducible] noncomputable def ec53842_1252_1_2441 :
    Nat :=
  Nat.add ec53842_1252_1_2128 (nat_lit 0)

@[reducible] noncomputable def ec53842_1252_1_2446 :
    Nat :=
  ec53842_1252_1_1350 ec53842_1252_1_740

@[reducible] noncomputable def ec53842_1252_1_2456 :
    Nat :=
  ec53842_1252_1_1312 ec53842_1252_1_823

@[reducible] noncomputable def ec53842_1252_1_2471 :
    Nat :=
  ec53842_1252_1_1351 ec53842_1252_1_718

@[reducible] noncomputable def ec53842_1252_1_2499 :
    Nat :=
  ec53842_1252_1_1347 ec53842_1252_1_718

@[reducible] noncomputable def ec53842_1252_1_2562 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 1382020159)) ec53842_1252_1_2132

@[reducible] noncomputable def ec53842_1252_1_2577 :
    Nat :=
  Nat.add ec53842_1252_1_1274 ec53842_1252_1_1179

@[reducible] noncomputable def ec53842_1252_1_2583 :
    Nat :=
  Nat.add ec53842_1252_1_1298 ec53842_1252_1_1267

@[reducible] noncomputable def ec53842_1252_1_2600 :
    Nat :=
  Nat.add ec53842_1252_1_1147 ec53842_1252_1_1049

@[reducible] noncomputable def ec53842_1252_1_2638 :
    Nat :=
  Nat.mul (nat_lit 10) ec53842_1252_1_2383

@[reducible] noncomputable def ec53842_1252_1_2643 :
    Nat :=
  Nat.mul (nat_lit 64) ec53842_1252_1_2499

@[reducible] noncomputable def ec53842_1252_1_2648 :
    Nat :=
  ec53842_1252_1_964 ec53842_1252_1_1378

@[reducible] noncomputable def ec53842_1252_1_2658 :
    Nat :=
  Nat.add ec53842_1252_1_1367 ec53842_1252_1_741

@[reducible] noncomputable def ec53842_1252_1_2672 :
    Nat :=
  Nat.add ec53842_1252_1_1072 ec53842_1252_1_1128

@[reducible] noncomputable def ec53842_1252_1_2719 :
    Nat :=
  Nat.mul (nat_lit 10) ec53842_1252_1_2471

@[reducible] noncomputable def ec53842_1252_1_2743 :
    Nat :=
  ec53842_1252_1_207 ec53842_1252_1_2441

@[reducible] noncomputable def ec53842_1252_1_2799 :
    Nat :=
  Nat.add ec53842_1252_1_1044 ec53842_1252_1_1529

@[reducible] noncomputable def ec53842_1252_1_2804 :
    Nat :=
  Nat.add ec53842_1252_1_1139 ec53842_1252_1_1499

@[reducible] noncomputable def ec53842_1252_1_2821 :
    Nat :=
  Nat.add ec53842_1252_1_1052 ec53842_1252_1_1450

@[reducible] noncomputable def ec53842_1252_1_2825 :
    Nat :=
  Nat.add ec53842_1252_1_1688 ec53842_1252_1_1220

@[reducible] noncomputable def ec53842_1252_1_2898 :
    Nat :=
  Nat.add ec53842_1252_1_1016 ec53842_1252_1_1794

@[reducible] noncomputable def ec53842_1252_1_2948 :
    Nat :=
  Nat.add ec53842_1252_1_1694 ec53842_1252_1_1564

@[reducible] noncomputable def ec53842_1252_1_2989 :
    Nat :=
  Nat.add ec53842_1252_1_1573 ec53842_1252_1_1485

@[reducible] noncomputable def ec53842_1252_1_2990 :
    Nat :=
  Nat.add ec53842_1252_1_1507 ec53842_1252_1_1470

@[reducible] noncomputable def ec53842_1252_1_3080 :
    Nat :=
  Nat.add ec53842_1252_1_1511 ec53842_1252_1_1404

@[reducible] noncomputable def ec53842_1252_1_3089 :
    Nat :=
  Nat.add ec53842_1252_1_1629 ec53842_1252_1_1736

@[reducible] noncomputable def ec53842_1252_1_3152 :
    Nat :=
  ec53842_1252_1_248 ec53842_1252_1_2821

@[reducible] noncomputable def ec53842_1252_1_3167 :
    Nat :=
  Nat.add ec53842_1252_1_2076 ec53842_1252_1_1474

@[reducible] noncomputable def ec53842_1252_1_3173 :
    Nat :=
  Nat.add ec53842_1252_1_1886 ec53842_1252_1_1755

@[reducible] noncomputable def ec53842_1252_1_3204 :
    Nat :=
  Nat.add ec53842_1252_1_1620 ec53842_1252_1_1977

@[reducible] noncomputable def ec53842_1252_1_3225 :
    Nat :=
  Nat.add ec53842_1252_1_2214 ec53842_1252_1_1043

@[reducible] noncomputable def ec53842_1252_1_3230 :
    Nat :=
  Nat.add ec53842_1252_1_1602 ec53842_1252_1_1975

@[reducible] noncomputable def ec53842_1252_1_3234 :
    Nat :=
  Nat.add ec53842_1252_1_1928 ec53842_1252_1_1702

@[reducible] noncomputable def ec53842_1252_1_3260 :
    Nat :=
  Nat.add ec53842_1252_1_1513 ec53842_1252_1_2061

@[reducible] noncomputable def ec53842_1252_1_3272 :
    Nat :=
  Nat.add ec53842_1252_1_1418 ec53842_1252_1_1976

@[reducible] noncomputable def ec53842_1252_1_3306 :
    Nat :=
  Nat.add ec53842_1252_1_1789 ec53842_1252_1_1914

@[reducible] noncomputable def ec53842_1252_1_3314 :
    Nat :=
  Nat.add ec53842_1252_1_1554 ec53842_1252_1_1885

@[reducible] noncomputable def ec53842_1252_1_3315 :
    Nat :=
  Nat.add ec53842_1252_1_2048 ec53842_1252_1_1621

@[reducible] noncomputable def ec53842_1252_1_3316 :
    Nat :=
  Nat.add ec53842_1252_1_1706 ec53842_1252_1_1869

@[reducible] noncomputable def ec53842_1252_1_3318 :
    Nat :=
  Nat.add ec53842_1252_1_1884 ec53842_1252_1_1605

@[reducible] noncomputable def ec53842_1252_1_3319 :
    Nat :=
  Nat.add ec53842_1252_1_1433 ec53842_1252_1_2045

@[reducible] noncomputable def ec53842_1252_1_3326 :
    Nat :=
  Nat.add ec53842_1252_1_1488 ec53842_1252_1_1966

@[reducible] noncomputable def ec53842_1252_1_3329 :
    Nat :=
  Nat.add ec53842_1252_1_1780 ec53842_1252_1_1855

@[reducible] noncomputable def ec53842_1252_1_3334 :
    Nat :=
  Nat.add ec53842_1252_1_1719 ec53842_1252_1_2011

@[reducible] noncomputable def ec53842_1252_1_3385 :
    Nat :=
  Nat.add ec53842_1252_1_2137 ec53842_1252_1_1791

@[reducible] noncomputable def ec53842_1252_1_3434 :
    Nat :=
  Nat.add ec53842_1252_1_1636 ec53842_1252_1_2263

@[reducible] noncomputable def ec53842_1252_1_3449 :
    Nat :=
  Nat.add ec53842_1252_1_1740 ec53842_1252_1_2309

@[reducible] noncomputable def ec53842_1252_1_3450 :
    Nat :=
  Nat.add ec53842_1252_1_2136 ec53842_1252_1_1539

@[reducible] noncomputable def ec53842_1252_1_3457 :
    Nat :=
  Nat.add ec53842_1252_1_2322 ec53842_1252_1_1521

@[reducible] noncomputable def ec53842_1252_1_3460 :
    Nat :=
  Nat.add ec53842_1252_1_2323 ec53842_1252_1_1432

@[reducible] noncomputable def ec53842_1252_1_3478 :
    Nat :=
  Nat.add ec53842_1252_1_2008 ec53842_1252_1_2079

@[reducible] noncomputable def ec53842_1252_1_3494 :
    Nat :=
  Nat.add ec53842_1252_1_2461 ec53842_1252_1_1172

@[reducible] noncomputable def ec53842_1252_1_3536 :
    Nat :=
  Nat.add ec53842_1252_1_1382 ec53842_1252_1_2296

@[reducible] noncomputable def ec53842_1252_1_3558 :
    Nat :=
  ec53842_1252_1_282 ec53842_1252_1_3334

@[reducible] noncomputable def ec53842_1252_1_3563 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 4294967295)) ec53842_1252_1_3326

@[reducible] noncomputable def ec53842_1252_1_3564 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 30000)) ec53842_1252_1_3329

@[reducible] noncomputable def ec53842_1252_1_3567 :
    Nat :=
  ec53842_1252_1_287 ec53842_1252_1_3315

@[reducible] noncomputable def ec53842_1252_1_3569 :
    Nat :=
  ec53842_1252_1_282 ec53842_1252_1_3319

@[reducible] noncomputable def ec53842_1252_1_3574 :
    Nat :=
  ec53842_1252_1_282 ec53842_1252_1_3314

@[reducible] noncomputable def ec53842_1252_1_3576 :
    Nat :=
  ec53842_1252_1_282 ec53842_1252_1_3306

@[reducible] noncomputable def ec53842_1252_1_3578 :
    Nat :=
  ec53842_1252_1_311 ec53842_1252_1_3167

@[reducible] noncomputable def ec53842_1252_1_3579 :
    Nat :=
  ec53842_1252_1_282 ec53842_1252_1_3272

@[reducible] noncomputable def ec53842_1252_1_3591 :
    Nat :=
  ec53842_1252_1_282 ec53842_1252_1_3318

@[reducible] noncomputable def ec53842_1252_1_3594 :
    Nat :=
  ec53842_1252_1_282 ec53842_1252_1_3316

@[reducible] noncomputable def ec53842_1252_1_3597 :
    Nat :=
  ec53842_1252_1_165 ec53842_1252_1_3260

@[reducible] noncomputable def ec53842_1252_1_3607 :
    Nat :=
  Nat.add ec53842_1252_1_2365 ec53842_1252_1_1436

@[reducible] noncomputable def ec53842_1252_1_3640 :
    Nat :=
  Nat.add ec53842_1252_1_2179 ec53842_1252_1_2034

@[reducible] noncomputable def ec53842_1252_1_3704 :
    Nat :=
  Nat.add ec53842_1252_1_2330 ec53842_1252_1_2091

@[reducible] noncomputable def ec53842_1252_1_3744 :
    Nat :=
  Nat.add ec53842_1252_1_1904 ec53842_1252_1_2252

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

@[reducible] noncomputable def ec53842_1252_1_3806 :
    Nat :=
  Nat.add ec53842_1252_1_2317 ec53842_1252_1_2135

@[reducible] noncomputable def ec53842_1252_1_3924 :
    Nat :=
  Nat.add ec53842_1252_1_1993 ec53842_1252_1_2419

@[reducible] noncomputable def ec53842_1252_1_3986 :
    Nat :=
  Nat.add ec53842_1252_1_1808 ec53842_1252_1_2577

@[reducible] noncomputable def ec53842_1252_1_3991 :
    Nat :=
  ec53842_1252_1_311 ec53842_1252_1_3640

@[reducible] noncomputable def ec53842_1252_1_4051 :
    Nat :=
  Nat.add ec53842_1252_1_2201 ec53842_1252_1_2424

@[reducible] noncomputable def ec53842_1252_1_4161 :
    Nat :=
  ec53842_1252_1_311 ec53842_1252_1_3924

@[reducible] noncomputable def ec53842_1252_1_4175 :
    Nat :=
  Nat.add ec53842_1252_1_1838 ec53842_1252_1_2825

@[reducible] noncomputable def ec53842_1252_1_4253 :
    Nat :=
  Nat.add ec53842_1252_1_2719 ec53842_1252_1_2197

@[reducible] noncomputable def ec53842_1252_1_4278 :
    Nat :=
  Nat.add ec53842_1252_1_2216 ec53842_1252_1_2638

@[reducible] noncomputable def ec53842_1252_1_4328 :
    Nat :=
  ec53842_1252_1_248 ec53842_1252_1_4051

@[reducible] noncomputable def ec53842_1252_1_4500 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 1599)) ec53842_1252_1_4253

@[reducible] noncomputable def ec53842_1252_1_4539 :
    Nat :=
  Nat.add ec53842_1252_1_2159 ec53842_1252_1_2948

@[reducible] noncomputable def ec53842_1252_1_4610 :
    Nat :=
  Nat.add ec53842_1252_1_2239 ec53842_1252_1_3089

@[reducible] noncomputable def ec53842_1252_1_4647 :
    Nat :=
  Nat.add ec53842_1252_1_2127 ec53842_1252_1_2989

@[reducible] noncomputable def ec53842_1252_1_4664 :
    Nat :=
  Nat.add ec53842_1252_1_2335 ec53842_1252_1_2939

@[reducible] noncomputable def ec53842_1252_1_4666 :
    Nat :=
  Nat.add ec53842_1252_1_2294 ec53842_1252_1_2990

@[reducible] noncomputable def ec53842_1252_1_4668 :
    Nat :=
  Nat.add ec53842_1252_1_2176 ec53842_1252_1_3080

@[reducible] noncomputable def ec53842_1252_1_4877 :
    Nat :=
  ec53842_1252_1_282 ec53842_1252_1_4647

@[reducible] noncomputable def ec53842_1252_1_4923 :
    Nat :=
  Nat.add ec53842_1252_1_2111 ec53842_1252_1_3591

@[reducible] noncomputable def ec53842_1252_1_4997 :
    Nat :=
  Nat.add ec53842_1252_1_2456 ec53842_1252_1_3230

@[reducible] noncomputable def ec53842_1252_1_5166 :
    Nat :=
  Nat.add ec53842_1252_1_3607 ec53842_1252_1_2303

@[reducible] noncomputable def ec53842_1252_1_5179 :
    Nat :=
  ec53842_1252_1_248 ec53842_1252_1_4997

@[reducible] noncomputable def ec53842_1252_1_5319 :
    Nat :=
  ec53842_1252_1_311 ec53842_1252_1_5166

@[reducible] noncomputable def ec53842_1252_1_5429 :
    Nat :=
  Nat.add ec53842_1252_1_2446 ec53842_1252_1_3806

@[reducible] noncomputable def ec53842_1252_1_5507 :
    Nat :=
  Nat.add ec53842_1252_1_3991 ec53842_1252_1_2562

@[reducible] noncomputable def ec53842_1252_1_5622 :
    Nat :=
  ec53842_1252_1_311 ec53842_1252_1_5429

@[reducible] noncomputable def ec53842_1252_1_5757 :
    Nat :=
  Nat.add ec53842_1252_1_3173 ec53842_1252_1_3563

@[reducible] noncomputable def ec53842_1252_1_5766 :
    Nat :=
  Nat.add ec53842_1252_1_3576 ec53842_1252_1_3234

@[reducible] noncomputable def ec53842_1252_1_5956 :
    Nat :=
  Nat.add ec53842_1252_1_2123 ec53842_1252_1_4877

@[reducible] noncomputable def ec53842_1252_1_6070 :
    Nat :=
  Nat.add ec53842_1252_1_2743 ec53842_1252_1_4500

@[reducible] noncomputable def ec53842_1252_1_6654 :
    Nat :=
  Nat.add ec53842_1252_1_3594 ec53842_1252_1_4664

@[reducible] noncomputable def ec53842_1252_1_7102 :
    Nat :=
  Nat.add ec53842_1252_1_5179 ec53842_1252_1_3744

@[reducible] noncomputable def ec53842_1252_1_7274 :
    Nat :=
  Nat.add ec53842_1252_1_3771 ec53842_1252_1_5319

@[reducible] noncomputable def ec53842_1252_1_7651 :
    Nat :=
  Nat.add ec53842_1252_1_4161 ec53842_1252_1_5622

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

@[reducible] noncomputable def ec53842_1252_1_21322 :
    Nat → Nat → Nat → Nat.Primes → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1951035452224365405039452209157621699911154500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1951035452224365405039452209157621699911154500) ec53842_1252_1_4988) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1951035452224365405039452209157621699911154500) ec53842_1252_1_4988 (ec53842_1252_1_12278 s) (ec53842_1252_1_21315 c k s p B)

@[reducible] noncomputable def ec53842_1252_1_21325 :
    Nat → Nat → Nat → Nat.Primes → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 190658605344196358897279427811492541235300) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 190658605344196358897279427811492541235300) ec53842_1252_1_5555) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 190658605344196358897279427811492541235300) ec53842_1252_1_5555 (ec53842_1252_1_12342 s) (ec53842_1252_1_21321 c k s p B)

@[reducible] noncomputable def ec53842_1252_1_21326 :
    Nat → Nat → Nat → Nat.Primes → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1951035452224365405039452209157621699911154500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1951035452224365405039452209157621699911154500) ec53842_1252_1_5125) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1951035452224365405039452209157621699911154500) ec53842_1252_1_5125 (ec53842_1252_1_11914 s) (ec53842_1252_1_21322 c k s p B)

@[reducible] noncomputable def ec53842_1252_1_21329 :
    Nat → Nat → Nat → Nat.Primes → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 190658605344196358897279427811492541235300) ec53842_1252_1_5708 (ec53842_1252_1_21325 c k s p B)

@[reducible] noncomputable def ec53842_1252_1_21343 :
    Nat → Nat → Nat → Nat.Primes → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1951035452224365405039452209157621699911154500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1951035452224365405039452209157621699911154500) ec53842_1252_1_5282) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1951035452224365405039452209157621699911154500) ec53842_1252_1_5282 (ec53842_1252_1_614 c) (ec53842_1252_1_21326 c k s p B)

@[reducible] noncomputable def ec53842_1252_1_21345 :
    Nat → Nat → Nat → Nat.Primes → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1773580496000225252146077836982722630556514133200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_5688) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_5688 (ec53842_1252_1_20271 c s p) (ec53842_1252_1_21313 c k s p B)

@[reducible] noncomputable def ec53842_1252_1_21347 :
    Nat → Nat → Nat → Nat.Primes → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1951035452224365405039452209157621699911154500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1951035452224365405039452209157621699911154500) ec53842_1252_1_5442) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1951035452224365405039452209157621699911154500) ec53842_1252_1_5442 (ec53842_1252_1_20054 s B) (ec53842_1252_1_21343 c k s p B)

@[reducible] noncomputable def ec53842_1252_1_21348 :
    Nat → Nat → Nat → Nat.Primes → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1773580496000225252146077836982722630556514133200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_5811) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_5811 (ec53842_1252_1_20099 s p) (ec53842_1252_1_21345 c k s p B)

@[reducible] noncomputable def ec53842_1252_1_21349 :
    Nat → Nat → Nat → Nat.Primes → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1951035452224365405039452209157621699911154500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1951035452224365405039452209157621699911154500) ec53842_1252_1_5489) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1951035452224365405039452209157621699911154500) ec53842_1252_1_5489 (ec53842_1252_1_11881 s) (ec53842_1252_1_21347 c k s p B)

@[reducible] noncomputable def ec53842_1252_1_21350 :
    Nat → Nat → Nat → Nat.Primes → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1773580496000225252146077836982722630556514133200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_5904) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_5904 (ec53842_1252_1_12324 s) (ec53842_1252_1_21348 c k s p B)

@[reducible] noncomputable def ec53842_1252_1_21352 :
    Nat → Nat → Nat → Nat.Primes → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1773580496000225252146077836982722630556514133200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_6051) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_6051 (ec53842_1252_1_20061 s p) (ec53842_1252_1_21350 c k s p B)

@[reducible] noncomputable def ec53842_1252_1_21355 :
    Nat → Nat → Nat → Nat.Primes → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1951035452224365405039452209157621699911154500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1951035452224365405039452209157621699911154500) ec53842_1252_1_5692) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1951035452224365405039452209157621699911154500) ec53842_1252_1_5692 (ec53842_1252_1_20294 s p) (ec53842_1252_1_21349 c k s p B)

@[reducible] noncomputable def ec53842_1252_1_21359 :
    Nat → Nat → Nat → Nat.Primes → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1773580496000225252146077836982722630556514133200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_6185) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_6185 (ec53842_1252_1_19956 s B) (ec53842_1252_1_21352 c k s p B)

@[reducible] noncomputable def ec53842_1252_1_21362 :
    Nat → Nat → Nat → Nat.Primes → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1951035452224365405039452209157621699911154500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1951035452224365405039452209157621699911154500) ec53842_1252_1_5841) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1951035452224365405039452209157621699911154500) ec53842_1252_1_5841 (ec53842_1252_1_20061 s p) (ec53842_1252_1_21355 c k s p B)

@[reducible] noncomputable def ec53842_1252_1_21363 :
    Nat → Nat → Nat → Nat.Primes → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1773580496000225252146077836982722630556514133200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_6347) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_6347 (ec53842_1252_1_19811 s B) (ec53842_1252_1_21359 c k s p B)

@[reducible] noncomputable def ec53842_1252_1_21364 :
    Nat → Nat → Nat → Nat.Primes → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1951035452224365405039452209157621699911154500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1951035452224365405039452209157621699911154500) ec53842_1252_1_5915) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1951035452224365405039452209157621699911154500) ec53842_1252_1_5915 (ec53842_1252_1_11878 s) (ec53842_1252_1_21362 c k s p B)

@[reducible] noncomputable def ec53842_1252_1_21365 :
    Nat → Nat → Nat → Nat.Primes → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1773580496000225252146077836982722630556514133200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_6434) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_6434 (ec53842_1252_1_12342 s) (ec53842_1252_1_21363 c k s p B)

@[reducible] noncomputable def ec53842_1252_1_21366 :
    Nat → Nat → Nat → Nat.Primes → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1951035452224365405039452209157621699911154500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1951035452224365405039452209157621699911154500) ec53842_1252_1_6092) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1951035452224365405039452209157621699911154500) ec53842_1252_1_6092 (ec53842_1252_1_12120 s) (ec53842_1252_1_21364 c k s p B)

@[reducible] noncomputable def ec53842_1252_1_21367 :
    Nat → Nat → Nat → Nat.Primes → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1773580496000225252146077836982722630556514133200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_6630) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_6630 (ec53842_1252_1_12272 s) (ec53842_1252_1_21365 c k s p B)

@[reducible] noncomputable def ec53842_1252_1_21368 :
    Nat → Nat → Nat → Nat.Primes → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1773580496000225252146077836982722630556514133200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_6736) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_6736 (ec53842_1252_1_12288 s) (ec53842_1252_1_21367 c k s p B)

@[reducible] noncomputable def ec53842_1252_1_21369 :
    Nat → Nat → Nat → Nat.Primes → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1951035452224365405039452209157621699911154500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1951035452224365405039452209157621699911154500) ec53842_1252_1_6220) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1951035452224365405039452209157621699911154500) ec53842_1252_1_6220 (ec53842_1252_1_19956 s B) (ec53842_1252_1_21366 c k s p B)

@[reducible] noncomputable def ec53842_1252_1_21371 :
    Nat → Nat → Nat → Nat.Primes → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1951035452224365405039452209157621699911154500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1951035452224365405039452209157621699911154500) ec53842_1252_1_6381) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1951035452224365405039452209157621699911154500) ec53842_1252_1_6381 (ec53842_1252_1_12342 s) (ec53842_1252_1_21369 c k s p B)

@[reducible] noncomputable def ec53842_1252_1_21373 :
    Nat → Nat → Nat → Nat.Primes → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1951035452224365405039452209157621699911154500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1951035452224365405039452209157621699911154500) ec53842_1252_1_6454) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1951035452224365405039452209157621699911154500) ec53842_1252_1_6454 (ec53842_1252_1_12281 s) (ec53842_1252_1_21371 c k s p B)

@[reducible] noncomputable def ec53842_1252_1_21374 :
    Nat → Nat → Nat → Nat.Primes → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1773580496000225252146077836982722630556514133200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_6823) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_6823 (ec53842_1252_1_20096 s p) (ec53842_1252_1_21368 c k s p B)

@[reducible] noncomputable def ec53842_1252_1_21376 :
    Nat → Nat → Nat → Nat.Primes → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1773580496000225252146077836982722630556514133200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_6892) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_6892 (ec53842_1252_1_12512 s) (ec53842_1252_1_21374 c k s p B)

@[reducible] noncomputable def ec53842_1252_1_21378 :
    Nat → Nat → Nat → Nat.Primes → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1773580496000225252146077836982722630556514133200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_7045) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_7045 (ec53842_1252_1_12166 s) (ec53842_1252_1_21376 c k s p B)

@[reducible] noncomputable def ec53842_1252_1_21379 :
    Nat → Nat → Nat → Nat.Primes → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1951035452224365405039452209157621699911154500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1951035452224365405039452209157621699911154500) ec53842_1252_1_6599) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1951035452224365405039452209157621699911154500) ec53842_1252_1_6599 (ec53842_1252_1_20183 s p) (ec53842_1252_1_21373 c k s p B)

@[reducible] noncomputable def ec53842_1252_1_21380 :
    Nat → Nat → Nat → Nat.Primes → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1773580496000225252146077836982722630556514133200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_7173) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_7173 (ec53842_1252_1_12135 s) (ec53842_1252_1_21378 c k s p B)

@[reducible] noncomputable def ec53842_1252_1_21382 :
    Nat → Nat → Nat → Nat.Primes → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1773580496000225252146077836982722630556514133200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_7298) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_7298 (ec53842_1252_1_11835 s) (ec53842_1252_1_21380 c k s p B)

@[reducible] noncomputable def ec53842_1252_1_21383 :
    Nat → Nat → Nat → Nat.Primes → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1951035452224365405039452209157621699911154500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1951035452224365405039452209157621699911154500) ec53842_1252_1_6696) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1951035452224365405039452209157621699911154500) ec53842_1252_1_6696 (ec53842_1252_1_12166 s) (ec53842_1252_1_21379 c k s p B)

@[reducible] noncomputable def ec53842_1252_1_21384 :
    Nat → Nat → Nat → Nat.Primes → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1773580496000225252146077836982722630556514133200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_7345) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_7345 (ec53842_1252_1_11923 s) (ec53842_1252_1_21382 c k s p B)

@[reducible] noncomputable def ec53842_1252_1_21385 :
    Nat → Nat → Nat → Nat.Primes → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1951035452224365405039452209157621699911154500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1951035452224365405039452209157621699911154500) ec53842_1252_1_6851) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1951035452224365405039452209157621699911154500) ec53842_1252_1_6851 (ec53842_1252_1_12743 s) (ec53842_1252_1_21383 c k s p B)

@[reducible] noncomputable def ec53842_1252_1_21388 :
    Nat → Nat → Nat → Nat.Primes → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1951035452224365405039452209157621699911154500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1951035452224365405039452209157621699911154500) ec53842_1252_1_6893) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1951035452224365405039452209157621699911154500) ec53842_1252_1_6893 (ec53842_1252_1_12135 s) (ec53842_1252_1_21385 c k s p B)

@[reducible] noncomputable def ec53842_1252_1_21389 :
    Nat → Nat → Nat → Nat.Primes → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1773580496000225252146077836982722630556514133200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_7484) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_7484 (ec53842_1252_1_11868 s) (ec53842_1252_1_21384 c k s p B)

@[reducible] noncomputable def ec53842_1252_1_21390 :
    Nat → Nat → Nat → Nat.Primes → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_7572 (ec53842_1252_1_21389 c k s p B)

@[reducible] noncomputable def ec53842_1252_1_21397 :
    Nat → Nat → Nat → Nat.Primes → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1951035452224365405039452209157621699911154500) ec53842_1252_1_7083 (ec53842_1252_1_21388 c k s p B)

@[reducible] noncomputable def ec53842_1252_1_22413 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36) ec53842_1252_1_381) :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_20408 s B

@[reducible] noncomputable def ec53842_1252_1_22415 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36) ec53842_1252_1_2203) :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_20677 s B

@[reducible] noncomputable def ec53842_1252_1_22419 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36) ec53842_1252_1_1509) :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_20622 s B

@[reducible] noncomputable def ec53842_1252_1_22420 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_20723 s B

@[reducible] noncomputable def ec53842_1252_1_22422 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36) ec53842_1252_1_1182) :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_20588 s B

@[reducible] noncomputable def ec53842_1252_1_22425 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36) (nat_lit 1)) :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_20220 s B

@[reducible] noncomputable def ec53842_1252_1_22427 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (k s : Nat) ↦ ec53842_1252_1_19722 k s

@[reducible] noncomputable def ec53842_1252_1_22431 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36) ec53842_1252_1_811) :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_20499 s B

@[reducible] noncomputable def ec53842_1252_1_22432 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36) ec53842_1252_1_1961) :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_20661 s B

@[reducible] noncomputable def ec53842_1252_1_22439 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36) ec53842_1252_1_189) :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_20360 s B

@[reducible] noncomputable def ec53842_1252_1_22922 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4456456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) ec53842_1252_1_241) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_20115 s p

@[reducible] noncomputable def ec53842_1252_1_22941 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_20501 s p

@[reducible] noncomputable def ec53842_1252_1_22943 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec53842_1252_1_69) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_20057 s p

@[reducible] noncomputable def ec53842_1252_1_22956 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_20534 s p

@[reducible] noncomputable def ec53842_1252_1_22957 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4980740) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4980740) ec53842_1252_1_219) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_20137 s p

@[reducible] noncomputable def ec53842_1252_1_22960 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_20157 s p

@[reducible] noncomputable def ec53842_1252_1_22970 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_20401 s p

@[reducible] noncomputable def ec53842_1252_1_22975 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4980740) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4980740) ec53842_1252_1_405) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_20285 s p

@[reducible] noncomputable def ec53842_1252_1_22978 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec53842_1252_1_464) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_20355 s p

@[reducible] noncomputable def ec53842_1252_1_23466 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 136) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 136) ec53842_1252_1_2976) :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_20797 s B

@[reducible] noncomputable def ec53842_1252_1_23554 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1208925819614629174771719000800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1208925819614629174771719000800) ec53842_1252_1_1375) :=
  fun (k s : Nat) ↦ ec53842_1252_1_19691 k s

@[reducible] noncomputable def ec53842_1252_1_23555 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (k s : Nat) ↦ ec53842_1252_1_19701 k s

@[reducible] noncomputable def ec53842_1252_1_23595 :
    Nat → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3600127704648171500445806374896543088) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3600127704648171500445806374896543088) ec53842_1252_1_3253) :=
  fun (k s : Nat) (B : Real) ↦ ec53842_1252_1_20551 k s B

@[reducible] noncomputable def ec53842_1252_1_23618 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (k s : Nat) ↦ ec53842_1252_1_19714 k s

@[reducible] noncomputable def ec53842_1252_1_23643 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec53842_1252_1_62) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_20377 s p

@[reducible] noncomputable def ec53842_1252_1_23650 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_20097 s p

@[reducible] noncomputable def ec53842_1252_1_23651 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_20321 s p

@[reducible] noncomputable def ec53842_1252_1_23668 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_20567 s p

@[reducible] noncomputable def ec53842_1252_1_23670 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec53842_1252_1_62) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_20381 s p

@[reducible] noncomputable def ec53842_1252_1_23673 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_20410 s p

@[reducible] noncomputable def ec53842_1252_1_23692 :
    Nat → Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1267650598173055508220557280457523300) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1267650598173055508220557280457523300) ec53842_1252_1_778) :=
  fun (c s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_20505 c s p

@[reducible] noncomputable def ec53842_1252_1_23722 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 186722937097108572650602508) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 186722937097108572650602508) ec53842_1252_1_517) :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_20207 s B

@[reducible] noncomputable def ec53842_1252_1_23724 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_20287 s B

@[reducible] noncomputable def ec53842_1252_1_23728 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 186722937097108572650602508) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 186722937097108572650602508) ec53842_1252_1_275) :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_20030 s B

@[reducible] noncomputable def ec53842_1252_1_23729 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12237074405596107417229885440004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12237074405596107417229885440004) ec53842_1252_1_10) :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_19937 s B

@[reducible] noncomputable def ec53842_1252_1_23738 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24474148811192214834459761967116) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24474148811192214834459761967116) ec53842_1252_1_108) :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_19927 s B

@[reducible] noncomputable def ec53842_1252_1_23749 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_20383 s B

@[reducible] noncomputable def ec53842_1252_1_23752 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_20297 s B

@[reducible] noncomputable def ec53842_1252_1_23913 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_20363 s B

@[reducible] noncomputable def ec53842_1252_1_23916 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec53842_1252_1_69) :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_20073 s B

@[reducible] noncomputable def ec53842_1252_1_23922 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_20330 s B

@[reducible] noncomputable def ec53842_1252_1_23923 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_20473 s B

@[reducible] noncomputable def ec53842_1252_1_23924 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_20306 s B

@[reducible] noncomputable def ec53842_1252_1_23935 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4642394470355423590391713103880) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4642394470355423590391713103880) ec53842_1252_1_95) :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_20146 s B

@[reducible] noncomputable def ec53842_1252_1_23941 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4642394470355423590391717560324) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4642394470355423590391717560324) ec53842_1252_1_19) :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_20156 s B

@[reducible] noncomputable def ec53842_1252_1_23942 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_20442 s B

@[reducible] noncomputable def ec53842_1252_1_23948 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_20222 s B

@[reducible] noncomputable def ec53842_1252_1_23950 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 70837317968069817973080068) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 70837317968069817973080068) ec53842_1252_1_258) :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_19944 s B

@[reducible] noncomputable def ec53842_1252_1_23960 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1080891692628018462732) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1080891692628018462732) ec53842_1252_1_383) :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_20062 s B

@[reducible] noncomputable def ec53842_1252_1_23975 :
    Nat → Nat → Nat.Primes → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 70837317968069817968623628) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 70837317968069817968623628) ec53842_1252_1_352) :=
  fun (c s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_20617 c s p B

@[reducible] noncomputable def ec53842_1252_1_23977 :
    Nat → Nat → Nat.Primes → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (c s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_20694 c s p B

@[reducible] noncomputable def ec53842_1252_1_23978 :
    Nat → Nat → Nat.Primes → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 70837317968069817968623628) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 70837317968069817968623628) ec53842_1252_1_233) :=
  fun (c s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_20479 c s p B

@[reducible] noncomputable def ec53842_1252_1_24003 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_23948 s B

@[reducible] noncomputable def ec53842_1252_1_24006 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4642394470355423590391717560324) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4642394470355423590391717560324) ec53842_1252_1_19) :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_23941 s B

@[reducible] noncomputable def ec53842_1252_1_24008 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_23924 s B

@[reducible] noncomputable def ec53842_1252_1_24012 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_23913 s B

@[reducible] noncomputable def ec53842_1252_1_24017 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec53842_1252_1_69) :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_23916 s B

@[reducible] noncomputable def ec53842_1252_1_24021 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_23942 s B

@[reducible] noncomputable def ec53842_1252_1_24024 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_23923 s B

@[reducible] noncomputable def ec53842_1252_1_24030 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 70837317968069817973080068) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 70837317968069817973080068) ec53842_1252_1_258) :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_23950 s B

@[reducible] noncomputable def ec53842_1252_1_24046 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1080891692628018462732) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1080891692628018462732) ec53842_1252_1_383) :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_23960 s B

@[reducible] noncomputable def ec53842_1252_1_24048 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4642394470355423590391713103880) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4642394470355423590391713103880) ec53842_1252_1_95) :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_23935 s B

@[reducible] noncomputable def ec53842_1252_1_24059 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_23922 s B

@[reducible] noncomputable def ec53842_1252_1_24062 :
    Nat → Nat → Nat.Primes → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (c s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_23977 c s p B

@[reducible] noncomputable def ec53842_1252_1_24063 :
    Nat → Nat → Nat.Primes → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 70837317968069817968623628) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 70837317968069817968623628) ec53842_1252_1_233) :=
  fun (c s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_23978 c s p B

@[reducible] noncomputable def ec53842_1252_1_24067 :
    Nat → Nat → Nat.Primes → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 70837317968069817968623628) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 70837317968069817968623628) ec53842_1252_1_352) :=
  fun (c s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_23975 c s p B

end Engine

end OAI.NumberTheory.Transcendence.LoopD
end


