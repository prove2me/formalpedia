-- Prove2me | Definitions.hex_f2.hex_69.Def_OAIQ840LP008
-- name    : OAIQ840LP008
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-15T14:33:56.100707+00:00
-- url     : https://prove2.me/theorems/f26976f4-4a4d-506e-b4fb-3be2205f278f
-- title:
--   Definitions bundle OAIQ840LP008 of the split of OpenAI, The conjectures of Leopoldt and Gross-Kuz'min
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.Transcendence.PadicLogarithms.algebraicIndependent_logarithms`, `OAI.NumberTheory.Transcendence.PadicLogarithms.logarithmRelationIdeal`, `OAI.NumberTheory.Transcendence.PadicLogarithms.logarithmMeasure`, `OAI.NumberTheory.Transcendence.PadicLogarithms.fourExponentials`, `OAI.NumberTheory.Transcendence.PadicLogarithms.leopoldt` and `OAI.NumberTheory.Transcendence.PadicLogarithms.grossKuzmin_localNormLog`, carved from OpenAI's openai/math development (OpenAI, *The conjectures of Leopoldt and Gross-Kuz'min*, OpenAI Math Release, December 11, 2026, result family 382, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 3137 declarations of OpenAI's Lean: 3130 definitions and 7 inductive types or structures. The definitions and types are `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_10`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_1000`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_10000`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_10001`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_10002`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_10003`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_10004`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_10005`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_10006`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_10007`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_10008`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_10009`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_1001`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_10010`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_10011`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_10012`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_10013`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_10014`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_10015`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_10016`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_10017`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_10018`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_10019`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_10020`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_10021`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_10022`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_10023`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_10024`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_10025`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_10026`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_10027`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_10028`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_10029`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_1003`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_10030`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_10031`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_10032`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_10034`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_10035`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_10036` and 3097 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: `Transcendence_MixedTate_LoopD_Scales`, `Transcendence_Mobile_Endpoint`, `Transcendence_Mobile_Scales`, `Transcendence_Tensor_Dual_LaurentSpec`, `Transcendence_Tensor_Dual_Multiplicity`, `Transcendence_Tensor_Robust_AmplifierSpec`, `Transcendence_Tensor_Robust_Final`, `Transcendence_Tensor_Robust_Labels`, `Transcendence_Tensor_Robust_Spec`, `Transcendence_Tensor_Sensor_Game`, `Transcendence_Tensor_Sensor_Gate`, `Transcendence_Tensor_Sensor_GateAPI`, `Transcendence_Tensor_Sensor_Lift`, `Transcendence_Tensor_Sensor_Principle`.
--
--   **Imports.** It imports the bundles `OAIQ840LP003`, `OAIQ840LP004`, `OAIQ840LP005` and `OAIQ840LP006` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ840LP010`, `OAIQ840LP011` and `OAIQ840LP012`; the statements `OAI.NumberTheory.Transcendence.Mobile.Layout.Machine.Small.opBound`, `OAI.NumberTheory.Transcendence.Mobile.Layout.cap_pos`, `OAI.NumberTheory.Transcendence.Mobile.Layout.chips_fit`, `OAI_NumberTheory_Transcendence_Mobile_Layout_down_terminal`, `OAI.NumberTheory.Transcendence.Mobile.Layout.dye_le`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ell_le_cap`, `OAI.NumberTheory.Transcendence.Mobile.Layout.nudge_bound`, `OAI.NumberTheory.Transcendence.Mobile.Layout.shift_le`, `OAI.NumberTheory.Transcendence.Mobile.Layout.toll_le`, `OAI.NumberTheory.Transcendence.Mobile.Layout.toll_to_quota` and `OAI.NumberTheory.Transcendence.Tensor.Sensor.SensorPrinciple.assembled`; the proofs of `OAI_NumberTheory_Transcendence_Compiler_Principle_assembled`, `OAI.NumberTheory.Transcendence.Mobile.Layout.Machine.Small.opBound`, `OAI.NumberTheory.Transcendence.Mobile.Layout.cap_pos`, `OAI.NumberTheory.Transcendence.Mobile.Layout.chips_fit`, `OAI.NumberTheory.Transcendence.Mobile.Layout.dye_le`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ell_le_cap`, `OAI.NumberTheory.Transcendence.Mobile.Layout.shift_le`, `OAI.NumberTheory.Transcendence.Mobile.Layout.toll_le`, `OAI.NumberTheory.Transcendence.Mobile.Layout.toll_to_quota` and `OAI.NumberTheory.Transcendence.Tensor.Sensor.SensorPrinciple.assembled`.
-- source:
--   OpenAI, The conjectures of Leopoldt and Gross-Kuz'min, OpenAI Math Release, December 11, 2026, https://github.com/openai/math (result family 382; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/The-conjectures-of-Leopoldt-and-Gross-Kuzmin-December-11-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/NumberTheory at commit 0a7d702

import Lean
import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Algebra.Group.Pi.Units
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.MvPolynomial.Polynomial
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.Ring.Defs
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.Analysis.Normed.Field.WithAbs
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.Normed.Ring.Finite
import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.Nullstellensatz
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Finsupp.Option
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.List.Nodup
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Sym.Card
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.LinearAlgebra.Matrix.Action
import Mathlib.LinearAlgebra.Matrix.Dual
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.PiTensorProduct.Basis
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.TensorProduct.Matrix
import Mathlib.LinearAlgebra.Vandermonde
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
import Mathlib.NumberTheory.NumberField.House
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
import Mathlib.NumberTheory.NumberField.ProductFormula
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.NumberTheory.Padics.ProperSpace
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
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RamificationInertia.Ramification
import Mathlib.RingTheory.Valuation.Integral
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.IrreducibleDef
import Mathlib.Topology.Algebra.Group.Matrix
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.Instances.AddCircle.Defs
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Instances.ZMod
import Definitions.hex_71.hex_c8.Def_OAIQ840LP003
import Definitions.hex_08.hex_9f.Def_OAIQ840LP004
import Definitions.hex_7b.hex_d0.Def_OAIQ840LP005
import Definitions.hex_2e.hex_cc.Def_OAIQ840LP006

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

@[reducible] noncomputable def ec53842_526_1_199 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 147573952589676412924) ec53842_526_1_55

@[reducible] noncomputable def ec53842_526_1_214 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 676) ec53842_526_1_149

@[reducible] noncomputable def ec53842_526_1_218 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1352) ec53842_526_1_15

@[reducible] noncomputable def ec53842_526_1_239 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 295147905179352825848) ec53842_526_1_142

@[reducible] noncomputable def ec53842_526_1_263 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3400) ec53842_526_1_126

@[reducible] noncomputable def ec53842_526_1_269 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 804) ec53842_526_1_146

@[reducible] noncomputable def ec53842_526_1_304 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5497558134685700) ec53842_526_1_43

@[reducible] noncomputable def ec53842_526_1_306 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) ec53842_526_1_1

@[reducible] noncomputable def ec53842_526_1_376 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 549756076036) ec53842_526_1_310

@[reducible] noncomputable def ec53842_526_1_377 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 168363582464) ec53842_526_1_286

@[reducible] noncomputable def ec53842_526_1_392 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 108) ec53842_526_1_277

@[reducible] noncomputable def ec53842_526_1_394 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36028522141319172) ec53842_526_1_252

@[reducible] noncomputable def ec53842_526_1_402 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83886120004) ec53842_526_1_215

@[reducible] noncomputable def ec53842_526_1_410 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 50700) ec53842_526_1_268

@[reducible] noncomputable def ec53842_526_1_423 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12808) ec53842_526_1_237

@[reducible] noncomputable def ec53842_526_1_435 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7067404288) ec53842_526_1_200

@[reducible] noncomputable def ec53842_526_1_444 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) ec53842_526_1_221

@[reducible] noncomputable def ec53842_526_1_458 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5993661440) ec53842_526_1_289

@[reducible] noncomputable def ec53842_526_1_465 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 552812744) ec53842_526_1_311

@[reducible] noncomputable def ec53842_526_1_467 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36028522136862728) ec53842_526_1_249

@[reducible] noncomputable def ec53842_526_1_469 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7434240) ec53842_526_1_206

@[reducible] noncomputable def ec53842_526_1_474 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 46137348) ec53842_526_1_192

@[reducible] noncomputable def ec53842_526_1_481 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 221360928884514619392) ec53842_526_1_275

@[reducible] noncomputable def ec53842_526_1_486 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5497558139142148) ec53842_526_1_276

@[reducible] noncomputable def ec53842_526_1_491 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 317544) ec53842_526_1_223

@[reducible] noncomputable def ec53842_526_1_599 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36028522136862984) ec53842_526_1_388

@[reducible] noncomputable def ec53842_526_1_612 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1204090116336170658072626156) ec53842_526_1_448

@[reducible] noncomputable def ec53842_526_1_618 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8388872) ec53842_526_1_371

@[reducible] noncomputable def ec53842_526_1_633 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 192186960) ec53842_526_1_395

@[reducible] noncomputable def ec53842_526_1_642 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 96094800) ec53842_526_1_400

@[reducible] noncomputable def ec53842_526_1_663 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5528191440) ec53842_526_1_378

@[reducible] noncomputable def ec53842_526_1_668 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 419433040) ec53842_526_1_480

@[reducible] noncomputable def ec53842_526_1_673 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 27090000) ec53842_526_1_401

@[reducible] noncomputable def ec53842_526_1_735 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 106024) ec53842_526_1_432

@[reducible] noncomputable def ec53842_526_1_739 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21970000) ec53842_526_1_472

@[reducible] noncomputable def ec53842_526_1_742 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26296400) ec53842_526_1_484

@[reducible] noncomputable def ec53842_526_1_833 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24178516392292583495434360008) ec53842_526_1_740

@[reducible] noncomputable def ec53842_526_1_853 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24173680689014124978735173160) ec53842_526_1_620

@[reducible] noncomputable def ec53842_526_1_1076 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2417851639229258349543436001200) ec53842_526_1_800

@[reducible] noncomputable def ec53842_526_1_1103 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1208925819614629174771718000800) ec53842_526_1_834

@[reducible] noncomputable def ec53842_526_1_1116 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 38685626227668133592694821200) ec53842_526_1_939

@[reducible] noncomputable def ec53842_526_1_1347 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) ec53842_526_1_1152

@[reducible] noncomputable def ec53842_526_1_1460 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 635007951189246000008) ec53842_526_1_1261

@[reducible] noncomputable def ec53842_526_1_1492 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3168999735389658099011939867394048100) ec53842_526_1_1257

@[reducible] noncomputable def ec53842_526_1_1499 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3802825035503772799794651732738048100) ec53842_526_1_1276

@[reducible] noncomputable def ec53842_526_1_1616 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1148479528633897716033127401600) ec53842_526_1_1561

@[reducible] noncomputable def ec53842_526_1_1639 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2535301200335566221169385594257408100) ec53842_526_1_1549

@[reducible] noncomputable def ec53842_526_1_1657 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4816360465344682632290504616884) ec53842_526_1_1580

@[reducible] noncomputable def ec53842_526_1_1658 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4792181948952390048795070376884) ec53842_526_1_1591

@[reducible] noncomputable def ec53842_526_1_1666 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2535301200335566221169385594152550500) ec53842_526_1_1571

@[reducible] noncomputable def ec53842_526_1_1689 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4352132950612665029178167202800) ec53842_526_1_1578

@[reducible] noncomputable def ec53842_526_1_1697 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 380295180044290304077334745635880980) ec53842_526_1_1547

@[reducible] noncomputable def ec53842_526_1_1726 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2417730746647296886625948830100) ec53842_526_1_1630

@[reducible] noncomputable def ec53842_526_1_1732 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19342813113834066796347432032) ec53842_526_1_1614

@[reducible] noncomputable def ec53842_526_1_1760 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48357032784585166990868560060) ec53842_526_1_1624

@[reducible] noncomputable def ec53842_526_1_1766 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 475337283820580319851995025794662800) ec53842_526_1_1683

@[reducible] noncomputable def ec53842_526_1_1790 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7673841750725358078882689837321420900) ec53842_526_1_1652

@[reducible] noncomputable def ec53842_526_1_1799 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3868562622766813359269486407200) ec53842_526_1_1633

@[reducible] noncomputable def ec53842_526_1_1800 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 967140655691703339817371601500) ec53842_526_1_1676

@[reducible] noncomputable def ec53842_526_1_1813 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9550513974955570480696532803200) ec53842_526_1_1692

@[reducible] noncomputable def ec53842_526_1_1871 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278458516699086856004400) ec53842_526_1_1777

@[reducible] noncomputable def ec53842_526_1_1884 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23643642967101374839131786929836025446500) ec53842_526_1_1744

@[reducible] noncomputable def ec53842_526_1_1888 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3147138140822320538567311360) ec53842_526_1_1727

@[reducible] noncomputable def ec53842_526_1_1912 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 198070406285660843994597457926556200) ec53842_526_1_1783

@[reducible] noncomputable def ec53842_526_1_2022 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 475368975085586025587033899021110800) ec53842_526_1_1964

@[reducible] noncomputable def ec53842_526_1_2114 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 316912650057057350391355958890400) ec53842_526_1_1935

@[reducible] noncomputable def ec53842_526_1_2191 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29273413366476476689592274127200) ec53842_526_1_2118

@[reducible] noncomputable def ec53842_526_1_2340 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2596148429267413814405987803026017485300) ec53842_526_1_2184

@[reducible] noncomputable def ec53842_526_1_2343 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5711526544388310391693173161176848664212) ec53842_526_1_2177

@[reducible] noncomputable def ec53842_526_1_2420 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 207691240516092870145196279868536487936100) ec53842_526_1_2194

@[reducible] noncomputable def ec53842_526_1_2596 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1038459371706965525762395120218935400) ec53842_526_1_2525

@[reducible] noncomputable def ec53842_526_1_2597 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_2505

@[reducible] noncomputable def ec53842_526_1_2639 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 118842243771396506396758474870001600) ec53842_526_1_2477

@[reducible] noncomputable def ec53842_526_1_2644 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 571152654438831039169317316117685443333600) ec53842_526_1_2517

@[reducible] noncomputable def ec53842_526_1_2701 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25961484292674138144059878005349298999600) ec53842_526_1_2605

@[reducible] noncomputable def ec53842_526_1_2712 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7605903601369376409392542387904908800) ec53842_526_1_2655

@[reducible] noncomputable def ec53842_526_1_2719 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_2597

@[reducible] noncomputable def ec53842_526_1_2721 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 118842243771396506396758474870001600) ec53842_526_1_2639

@[reducible] noncomputable def ec53842_526_1_2763 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 571152654438831039169317316117685443333600) ec53842_526_1_2644

@[reducible] noncomputable def ec53842_526_1_2764 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 494383734089009466610515255009216960) ec53842_526_1_2599

@[reducible] noncomputable def ec53842_526_1_2802 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec53842_526_1_487 ec53842_526_1_2260

@[reducible] noncomputable def ec53842_526_1_2810 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  ec53842_526_1_447 ec53842_526_1_2382

@[reducible] noncomputable def ec53842_526_1_2812 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  ec53842_526_1_447 ec53842_526_1_2361

@[reducible] noncomputable def ec53842_526_1_2818 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  ec53842_526_1_447 ec53842_526_1_2319

@[reducible] noncomputable def ec53842_526_1_2828 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 39614081257132168798919491623322700) ec53842_526_1_2767

@[reducible] noncomputable def ec53842_526_1_2837 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 571152654438831039169317316117685443333600) ec53842_526_1_2763

@[reducible] noncomputable def ec53842_526_1_2863 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25961484292674138144059878005349298999600) ec53842_526_1_2701

@[reducible] noncomputable def ec53842_526_1_2865 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_2719

@[reducible] noncomputable def ec53842_526_1_2868 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 118842243771396506396758474870001600) ec53842_526_1_2721

@[reducible] noncomputable def ec53842_526_1_2869 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 950737950171172051174067798566509800) ec53842_526_1_2786

@[reducible] noncomputable def ec53842_526_1_2878 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 494383734089009466610515255009216960) ec53842_526_1_2764

@[reducible] noncomputable def ec53842_526_1_2889 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7605903601369376409392542387904908800) ec53842_526_1_2712

@[reducible] noncomputable def ec53842_526_1_2920 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 317544) ec53842_526_1_491 ec53842_526_1_2356

@[reducible] noncomputable def ec53842_526_1_2923 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12808) ec53842_526_1_423 ec53842_526_1_2363

@[reducible] noncomputable def ec53842_526_1_2939 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7605903601369376409392542387904908800) ec53842_526_1_2889

@[reducible] noncomputable def ec53842_526_1_2942 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 571152654438831039169317316117685443333600) ec53842_526_1_2837

@[reducible] noncomputable def ec53842_526_1_2949 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25961484292674138144059878005349298999600) ec53842_526_1_2863

@[reducible] noncomputable def ec53842_526_1_2964 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2701680341736413912086309326251636300) ec53842_526_1_2895

@[reducible] noncomputable def ec53842_526_1_2970 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 118842243771396506396758474870001600) ec53842_526_1_2868

@[reducible] noncomputable def ec53842_526_1_2987 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 494383734089009466610515255009216960) ec53842_526_1_2878

@[reducible] noncomputable def ec53842_526_1_2993 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 39614081257132168798919491623322700) ec53842_526_1_2828

@[reducible] noncomputable def ec53842_526_1_2995 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7605903601369376409392542387904087600) ec53842_526_1_2857

@[reducible] noncomputable def ec53842_526_1_3015 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 950737950171172051174067798566509800) ec53842_526_1_2869

@[reducible] noncomputable def ec53842_526_1_3022 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_2865

@[reducible] noncomputable def ec53842_526_1_3037 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3400) ec53842_526_1_263 ec53842_526_1_2610

@[reducible] noncomputable def ec53842_526_1_3044 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  ec53842_526_1_488 ec53842_526_1_2687

@[reducible] noncomputable def ec53842_526_1_3062 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 571152654438831039169317316117685443333600) ec53842_526_1_2942

@[reducible] noncomputable def ec53842_526_1_3066 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7605903601369376409392542387904087600) ec53842_526_1_2995

@[reducible] noncomputable def ec53842_526_1_3092 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_3022

@[reducible] noncomputable def ec53842_526_1_3103 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 950737950171172051174067798566509800) ec53842_526_1_3015

@[reducible] noncomputable def ec53842_526_1_3116 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2701680341736413912086309326251636300) ec53842_526_1_2964

@[reducible] noncomputable def ec53842_526_1_3125 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3333377114562068854484305640304) ec53842_526_1_2985

@[reducible] noncomputable def ec53842_526_1_3126 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 118842243771396506396758474870001600) ec53842_526_1_2970

@[reducible] noncomputable def ec53842_526_1_3130 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7605903601369376409392542387904908800) ec53842_526_1_2939

@[reducible] noncomputable def ec53842_526_1_3141 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1352) ec53842_526_1_218 ec53842_526_1_2745

@[reducible] noncomputable def ec53842_526_1_3150 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 676) ec53842_526_1_214 ec53842_526_1_2717

@[reducible] noncomputable def ec53842_526_1_3152 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec53842_526_1_306 ec53842_526_1_2741

@[reducible] noncomputable def ec53842_526_1_3167 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 571152654438831039169317316117685443333600) ec53842_526_1_3062

@[reducible] noncomputable def ec53842_526_1_3169 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7605903601369376409392542387904087600) ec53842_526_1_3066

@[reducible] noncomputable def ec53842_526_1_3191 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2701680341736413912086309326251636300) ec53842_526_1_3116

@[reducible] noncomputable def ec53842_526_1_3198 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7605903601369376409392542387904908800) ec53842_526_1_3130

@[reducible] noncomputable def ec53842_526_1_3208 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_3092

@[reducible] noncomputable def ec53842_526_1_3237 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 118842243771396506396758474870001600) ec53842_526_1_3126

@[reducible] noncomputable def ec53842_526_1_3281 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_3208

@[reducible] noncomputable def ec53842_526_1_3303 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 118842243771396506396758474870001600) ec53842_526_1_3237

@[reducible] noncomputable def ec53842_526_1_3310 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7605903601369376409392542387904908800) ec53842_526_1_3198

@[reducible] noncomputable def ec53842_526_1_3321 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 571152654438831039169317316117685443333600) ec53842_526_1_3167

@[reducible] noncomputable def ec53842_526_1_3327 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7605903601369376409392542387904087600) ec53842_526_1_3169

@[reducible] noncomputable def ec53842_526_1_3398 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_3281

@[reducible] noncomputable def ec53842_526_1_3414 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 571152654438831039169317316117685443333600) ec53842_526_1_3321

@[reducible] noncomputable def ec53842_526_1_3417 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 118842243771396506396758474870001600) ec53842_526_1_3303

@[reducible] noncomputable def ec53842_526_1_3426 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7605903601369376409392542387904908800) ec53842_526_1_3310

@[reducible] noncomputable def ec53842_526_1_3453 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_3398

@[reducible] noncomputable def ec53842_526_1_3460 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 168363582464) ec53842_526_1_377 ec53842_526_1_3052

@[reducible] noncomputable def ec53842_526_1_3468 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5993661440) ec53842_526_1_458 ec53842_526_1_3038

@[reducible] noncomputable def ec53842_526_1_3477 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 571152654438831039169317316117685443333600) ec53842_526_1_3414

@[reducible] noncomputable def ec53842_526_1_3483 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7605903601369376409392542387904908800) ec53842_526_1_3426

@[reducible] noncomputable def ec53842_526_1_3497 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 118842243771396506396758474870001600) ec53842_526_1_3417

@[reducible] noncomputable def ec53842_526_1_3539 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_3453

@[reducible] noncomputable def ec53842_526_1_3548 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 118842243771396506396758474870001600) ec53842_526_1_3497

@[reducible] noncomputable def ec53842_526_1_3583 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  ec53842_526_1_447 ec53842_526_1_3269

@[reducible] noncomputable def ec53842_526_1_3588 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7605903601369376409392542387904908800) ec53842_526_1_3483

@[reducible] noncomputable def ec53842_526_1_3596 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 118842243771396506396758474870001600) ec53842_526_1_3548

@[reducible] noncomputable def ec53842_526_1_3602 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21970000) ec53842_526_1_739 ec53842_526_1_3159

@[reducible] noncomputable def ec53842_526_1_3620 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7605903601369376409392542387904908800) ec53842_526_1_3588

@[reducible] noncomputable def ec53842_526_1_3622 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 106024) ec53842_526_1_735 ec53842_526_1_3163

@[reducible] noncomputable def ec53842_526_1_3651 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 27090000) ec53842_526_1_673 ec53842_526_1_3158

@[reducible] noncomputable def ec53842_526_1_3653 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_3539

@[reducible] noncomputable def ec53842_526_1_3657 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 26296400) ec53842_526_1_742 ec53842_526_1_3164

@[reducible] noncomputable def ec53842_526_1_3700 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_3653

@[reducible] noncomputable def ec53842_526_1_3722 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 503944) ec53842_526_1_444 ec53842_526_1_3360

@[reducible] noncomputable def ec53842_526_1_3731 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  ec53842_526_1_611 ec53842_526_1_3354

@[reducible] noncomputable def ec53842_526_1_3758 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7605903601369376409392542387904908800) ec53842_526_1_3620

@[reducible] noncomputable def ec53842_526_1_3759 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7434240) ec53842_526_1_469 ec53842_526_1_3366

@[reducible] noncomputable def ec53842_526_1_3770 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 50700) ec53842_526_1_410 ec53842_526_1_3357

@[reducible] noncomputable def ec53842_526_1_3775 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  ec53842_526_1_611 ec53842_526_1_3364

@[reducible] noncomputable def ec53842_526_1_3776 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 108) ec53842_526_1_392 ec53842_526_1_3363

@[reducible] noncomputable def ec53842_526_1_3855 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_3700

@[reducible] noncomputable def ec53842_526_1_3901 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_3855

@[reducible] noncomputable def ec53842_526_1_3954 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_3901

@[reducible] noncomputable def ec53842_526_1_4003 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  ec53842_526_1_447 ec53842_526_1_3764

@[reducible] noncomputable def ec53842_526_1_4048 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_3954

@[reducible] noncomputable def ec53842_526_1_4084 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_4048

@[reducible] noncomputable def ec53842_526_1_4122 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  ec53842_526_1_447 ec53842_526_1_3900

@[reducible] noncomputable def ec53842_526_1_4154 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_4084

@[reducible] noncomputable def ec53842_526_1_4214 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_4154

@[reducible] noncomputable def ec53842_526_1_4288 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_4214

@[reducible] noncomputable def ec53842_526_1_4340 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_4288

@[reducible] noncomputable def ec53842_526_1_4376 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7067404288) ec53842_526_1_435 ec53842_526_1_4125

@[reducible] noncomputable def ec53842_526_1_4383 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_4340

@[reducible] noncomputable def ec53842_526_1_4428 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  ec53842_526_1_447 ec53842_526_1_4236

@[reducible] noncomputable def ec53842_526_1_4466 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_4383

@[reducible] noncomputable def ec53842_526_1_4515 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  ec53842_526_1_645 ec53842_526_1_4251

@[reducible] noncomputable def ec53842_526_1_4609 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 46137348) ec53842_526_1_474 ec53842_526_1_4353

@[reducible] noncomputable def ec53842_526_1_4952 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  ec53842_526_1_645 ec53842_526_1_4829

@[reducible] noncomputable def ec53842_526_1_6483 :
    Nat → Real :=
  fun (s : Nat) ↦ ec53842_526_1_6434 s ec53842_526_1_1638

@[reducible] noncomputable def ec53842_526_1_7052 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (s : Nat) ↦ ec53842_526_1_938 (ec53842_526_1_6990 s)

@[reducible] noncomputable def ec53842_526_1_7071 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 147573952589676412924) ec53842_526_1_199 (ec53842_526_1_6860 s)

@[reducible] noncomputable def ec53842_526_1_7077 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 295147905179352825848) ec53842_526_1_239 (ec53842_526_1_6845 s)

@[reducible] noncomputable def ec53842_526_1_7109 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 36028522136862984) ec53842_526_1_599 (ec53842_526_1_6911 s)

@[reducible] noncomputable def ec53842_526_1_7190 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5497558134685700) ec53842_526_1_304 (ec53842_526_1_7058 s)

@[reducible] noncomputable def ec53842_526_1_7215 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8388872) ec53842_526_1_618 (ec53842_526_1_7135 s)

@[reducible] noncomputable def ec53842_526_1_7237 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 419433040) ec53842_526_1_668 (ec53842_526_1_7122 s)

@[reducible] noncomputable def ec53842_526_1_7239 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5528191440) ec53842_526_1_663 (ec53842_526_1_7101 s)

@[reducible] noncomputable def ec53842_526_1_7248 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 96094800) ec53842_526_1_642 (ec53842_526_1_7120 s)

@[reducible] noncomputable def ec53842_526_1_7252 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 192186960) ec53842_526_1_633 (ec53842_526_1_7105 s)

@[reducible] noncomputable def ec53842_526_1_7261 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 552812744) ec53842_526_1_465 (ec53842_526_1_7104 s)

@[reducible] noncomputable def ec53842_526_1_7277 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (s : Nat) ↦ ec53842_526_1_581 (ec53842_526_1_7220 s)

@[reducible] noncomputable def ec53842_526_1_7340 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 221360928884514619392) ec53842_526_1_481 (ec53842_526_1_7194 s)

@[reducible] noncomputable def ec53842_526_1_7367 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (s : Nat) ↦ ec53842_526_1_581 (ec53842_526_1_7337 s)

@[reducible] noncomputable def ec53842_526_1_7412 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 36028522136862728) ec53842_526_1_467 (ec53842_526_1_7315 s)

@[reducible] noncomputable def ec53842_526_1_7419 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (s : Nat) ↦ ec53842_526_1_581 (ec53842_526_1_7377 s)

@[reducible] noncomputable def ec53842_526_1_7420 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (s : Nat) ↦ ec53842_526_1_647 (ec53842_526_1_7371 s)

@[reducible] noncomputable def ec53842_526_1_7421 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (s : Nat) ↦ ec53842_526_1_647 (ec53842_526_1_7380 s)

@[reducible] noncomputable def ec53842_526_1_7440 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 36028522141319172) ec53842_526_1_394 (ec53842_526_1_7355 s)

@[reducible] noncomputable def ec53842_526_1_7446 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 83886120004) ec53842_526_1_402 (ec53842_526_1_7360 s)

@[reducible] noncomputable def ec53842_526_1_7448 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_488 (ec53842_526_1_7418 s B)

@[reducible] noncomputable def ec53842_526_1_7484 :
    (b : Type) → Fintype b → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (b : Type) (inst : Fintype b) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 804) ec53842_526_1_269 (ec53842_526_1_7381 b inst)

@[reducible] noncomputable def ec53842_526_1_7537 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (s : Nat) ↦ ec53842_526_1_1159 (ec53842_526_1_7513 s)

@[reducible] noncomputable def ec53842_526_1_7553 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 549756076036) ec53842_526_1_376 (ec53842_526_1_7490 s)

@[reducible] noncomputable def ec53842_526_1_7578 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_581 (ec53842_526_1_7562 s B)

@[reducible] noncomputable def ec53842_526_1_7588 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5497558139142148) ec53842_526_1_486 (ec53842_526_1_7544 s)

@[reducible] noncomputable def ec53842_526_1_7632 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1204090116336170658072626156) ec53842_526_1_612 (ec53842_526_1_7601 s)

@[reducible] noncomputable def ec53842_526_1_7732 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 24178516392292583495434360008) ec53842_526_1_833 (ec53842_526_1_7706 s)

@[reducible] noncomputable def ec53842_526_1_7734 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (s : Nat) ↦ ec53842_526_1_1159 (ec53842_526_1_7719 s)

@[reducible] noncomputable def ec53842_526_1_7743 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 38685626227668133592694821200) ec53842_526_1_1116 (ec53842_526_1_7707 s)

@[reducible] noncomputable def ec53842_526_1_7748 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 24173680689014124978735173160) ec53842_526_1_853 (ec53842_526_1_7700 s)

@[reducible] noncomputable def ec53842_526_1_7791 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_581 (ec53842_526_1_7778 s p)

@[reducible] noncomputable def ec53842_526_1_7815 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1208925819614629174771718000800) ec53842_526_1_1103 (ec53842_526_1_7755 s)

@[reducible] noncomputable def ec53842_526_1_7824 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2417851639229258349543436001200) ec53842_526_1_1076 (ec53842_526_1_7775 s)

@[reducible] noncomputable def ec53842_526_1_7868 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3168999735389658099011939867394048100) ec53842_526_1_1492 (ec53842_526_1_7833 s)

@[reducible] noncomputable def ec53842_526_1_7879 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3802825035503772799794651732738048100) ec53842_526_1_1499 (ec53842_526_1_7831 s)

@[reducible] noncomputable def ec53842_526_1_7927 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (s : Nat) ↦ ec53842_526_1_1159 (ec53842_526_1_7911 s)

@[reducible] noncomputable def ec53842_526_1_7970 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 635007951189246000008) ec53842_526_1_1460 (ec53842_526_1_7954 s)

@[reducible] noncomputable def ec53842_526_1_8011 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1148479528633897716033127401600) ec53842_526_1_1616 (ec53842_526_1_7965 s)

@[reducible] noncomputable def ec53842_526_1_8033 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 28) ec53842_526_1_1347 (ec53842_526_1_7994 s B)

@[reducible] noncomputable def ec53842_526_1_8049 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 28) ec53842_526_1_703 (ec53842_526_1_8020 s B)

@[reducible] noncomputable def ec53842_526_1_8052 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4352132950612665029178167202800) ec53842_526_1_1689 (ec53842_526_1_8027 s)

@[reducible] noncomputable def ec53842_526_1_8064 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 380295180044290304077334745635880980) ec53842_526_1_1697 (ec53842_526_1_8034 s)

@[reducible] noncomputable def ec53842_526_1_8105 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4792181948952390048795070376884) ec53842_526_1_1658 (ec53842_526_1_8060 s)

@[reducible] noncomputable def ec53842_526_1_8106 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4816360465344682632290504616884) ec53842_526_1_1657 (ec53842_526_1_8063 s)

@[reducible] noncomputable def ec53842_526_1_8161 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2535301200335566221169385594257408100) ec53842_526_1_1639 (ec53842_526_1_8132 s)

@[reducible] noncomputable def ec53842_526_1_8200 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2535301200335566221169385594152550500) ec53842_526_1_1666 (ec53842_526_1_8177 s)

@[reducible] noncomputable def ec53842_526_1_8234 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7673841750725358078882689837321420900) ec53842_526_1_1790 (ec53842_526_1_8216 s)

@[reducible] noncomputable def ec53842_526_1_8260 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2417730746647296886625948830100) ec53842_526_1_1726 (ec53842_526_1_8248 s p)

@[reducible] noncomputable def ec53842_526_1_8267 :
    Nat → (b : Type) → Fintype b → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 475337283820580319851995025794662800) ec53842_526_1_1766 (ec53842_526_1_8254 s b inst)

@[reducible] noncomputable def ec53842_526_1_8292 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 967140655691703339817371601500) ec53842_526_1_1800 (ec53842_526_1_8253 s p)

@[reducible] noncomputable def ec53842_526_1_8334 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3868562622766813359269486407200) ec53842_526_1_1799 (ec53842_526_1_8303 s p)

@[reducible] noncomputable def ec53842_526_1_8335 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9550513974955570480696532803200) ec53842_526_1_1813 (ec53842_526_1_8316 s p)

@[reducible] noncomputable def ec53842_526_1_8367 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3147138140822320538567311360) ec53842_526_1_1888 (ec53842_526_1_8321 s)

@[reducible] noncomputable def ec53842_526_1_8386 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 19342813113834066796347432032) ec53842_526_1_1732 (ec53842_526_1_8325 s)

@[reducible] noncomputable def ec53842_526_1_8408 :
    Nat → Nat.Primes → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_2482 (ec53842_526_1_8395 s p B)

@[reducible] noncomputable def ec53842_526_1_8421 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 198070406285660843994597457926556200) ec53842_526_1_1912 (ec53842_526_1_8379 s B)

@[reducible] noncomputable def ec53842_526_1_8428 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29273413366476476689592274127200) ec53842_526_1_2191 (ec53842_526_1_8370 s B)

@[reducible] noncomputable def ec53842_526_1_8458 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 207691240516092870145196279868536487936100) ec53842_526_1_2420 (ec53842_526_1_8415 s B)

@[reducible] noncomputable def ec53842_526_1_8470 :
    Nat → Nat.Primes → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_2482 (ec53842_526_1_8466 s p B)

@[reducible] noncomputable def ec53842_526_1_8502 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48357032784585166990868560060) ec53842_526_1_1760 (ec53842_526_1_8448 s p)

@[reducible] noncomputable def ec53842_526_1_8505 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 23643642967101374839131786929836025446500) ec53842_526_1_1884 (ec53842_526_1_8443 s p)

@[reducible] noncomputable def ec53842_526_1_8531 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2596148429267413814405987803026017485300) ec53842_526_1_2340 (ec53842_526_1_8459 s)

@[reducible] noncomputable def ec53842_526_1_8570 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4835703278458516699086856004400) ec53842_526_1_1871 (ec53842_526_1_8560 s p)

@[reducible] noncomputable def ec53842_526_1_8596 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 475368975085586025587033899021110800) ec53842_526_1_2022 (ec53842_526_1_8588 s B)

@[reducible] noncomputable def ec53842_526_1_8633 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 316912650057057350391355958890400) ec53842_526_1_2114 (ec53842_526_1_8627 s B)

@[reducible] noncomputable def ec53842_526_1_8686 :
    Nat → Nat.Primes → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5711526544388310391693173161176848664212) ec53842_526_1_2343 (ec53842_526_1_8681 s p B)

@[reducible] noncomputable def ec53842_526_1_8718 :
    Nat → (b : Type) → Fintype b → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3333377114562068854484305640304) ec53842_526_1_3125 (ec53842_526_1_8711 s b inst)

@[reducible] noncomputable def ec53842_526_1_8752 :
    Nat → Nat.Primes → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25961484292674138144059878005349298999600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25961484292674138144059878005349298999600) ec53842_526_1_2605) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25961484292674138144059878005349298999600) ec53842_526_1_2605 (ec53842_526_1_6932 s) (ec53842_526_1_8717 s p B)

@[reducible] noncomputable def ec53842_526_1_8753 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7605903601369376409392542387904087600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7605903601369376409392542387904087600) ec53842_526_1_2995) :=
  fun (s : Nat) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7605903601369376409392542387904087600) ec53842_526_1_2995 (ec53842_526_1_6760 s) (ec53842_526_1_8738 s B)

@[reducible] noncomputable def ec53842_526_1_8754 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1038459371706965525762395120218935400) ec53842_526_1_2596 (ec53842_526_1_8751 s p)

@[reducible] noncomputable def ec53842_526_1_8761 :
    Nat → Real → (b : Type) → Fintype b → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 950737950171172051174067798566509800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 950737950171172051174067798566509800) ec53842_526_1_2869) :=
  fun (s : Nat) (B : Real) (b : Type) (inst : Fintype b) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 950737950171172051174067798566509800) ec53842_526_1_2869 (ec53842_526_1_6952 s) (ec53842_526_1_8740 s B b inst)

@[reducible] noncomputable def ec53842_526_1_8769 :
    Nat → Nat.Primes → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 571152654438831039169317316117685443333600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 571152654438831039169317316117685443333600) ec53842_526_1_2644) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 571152654438831039169317316117685443333600) ec53842_526_1_2644 (ec53842_526_1_6717 s) (ec53842_526_1_8742 s p B)

@[reducible] noncomputable def ec53842_526_1_8772 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7605903601369376409392542387904908800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7605903601369376409392542387904908800) ec53842_526_1_2712) :=
  fun (s : Nat) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7605903601369376409392542387904908800) ec53842_526_1_2712 (ec53842_526_1_6496 s) (ec53842_526_1_8747 s B)

@[reducible] noncomputable def ec53842_526_1_8775 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 118842243771396506396758474870001600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 118842243771396506396758474870001600) ec53842_526_1_2639) :=
  fun (s : Nat) (p : Nat.Primes) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 118842243771396506396758474870001600) ec53842_526_1_2639 (ec53842_526_1_7266 s p) (ec53842_526_1_8712 s p)

@[reducible] noncomputable def ec53842_526_1_8776 :
    Nat → Nat.Primes → (b : Type) → Fintype b → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4401568460319631897754735851913885018459400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_2597) :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_2597 (ec53842_526_1_7132 s b inst) (ec53842_526_1_8741 s p b inst)

@[reducible] noncomputable def ec53842_526_1_8777 :
    Nat → Nat.Primes → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25961484292674138144059878005349298999600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25961484292674138144059878005349298999600) ec53842_526_1_2701) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25961484292674138144059878005349298999600) ec53842_526_1_2701 (ec53842_526_1_6537 s) (ec53842_526_1_8752 s p B)

@[reducible] noncomputable def ec53842_526_1_8778 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7605903601369376409392542387904087600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7605903601369376409392542387904087600) ec53842_526_1_3066) :=
  fun (s : Nat) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7605903601369376409392542387904087600) ec53842_526_1_3066 (ec53842_526_1_6502 s) (ec53842_526_1_8753 s B)

@[reducible] noncomputable def ec53842_526_1_8782 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 494383734089009466610515255009216960) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 494383734089009466610515255009216960) ec53842_526_1_2764) :=
  fun (s : Nat) (p : Nat.Primes) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 494383734089009466610515255009216960) ec53842_526_1_2764 (ec53842_526_1_6794 s) (ec53842_526_1_8750 s p)

@[reducible] noncomputable def ec53842_526_1_8784 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 39614081257132168798919491623322700) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 39614081257132168798919491623322700) ec53842_526_1_2828) :=
  fun (s : Nat) (p : Nat.Primes) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 39614081257132168798919491623322700) ec53842_526_1_2828 (ec53842_526_1_6987 s p) (ec53842_526_1_8746 s p)

@[reducible] noncomputable def ec53842_526_1_8785 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 118842243771396506396758474870001600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 118842243771396506396758474870001600) ec53842_526_1_2721) :=
  fun (s : Nat) (p : Nat.Primes) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 118842243771396506396758474870001600) ec53842_526_1_2721 (ec53842_526_1_6483 s) (ec53842_526_1_8775 s p)

@[reducible] noncomputable def ec53842_526_1_8786 :
    Nat → Real → (b : Type) → Fintype b → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 950737950171172051174067798566509800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 950737950171172051174067798566509800) ec53842_526_1_3015) :=
  fun (s : Nat) (B : Real) (b : Type) (inst : Fintype b) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 950737950171172051174067798566509800) ec53842_526_1_3015 (ec53842_526_1_6728 s) (ec53842_526_1_8761 s B b inst)

@[reducible] noncomputable def ec53842_526_1_8788 :
    Nat → Nat.Primes → (b : Type) → Fintype b → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4401568460319631897754735851913885018459400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_2719) :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_2719 (ec53842_526_1_6497 s) (ec53842_526_1_8776 s p b inst)

@[reducible] noncomputable def ec53842_526_1_8791 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 39614081257132168798919491623322700) ec53842_526_1_2993 (ec53842_526_1_8784 s p)

@[reducible] noncomputable def ec53842_526_1_8796 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7605903601369376409392542387904087600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7605903601369376409392542387904087600) ec53842_526_1_3169) :=
  fun (s : Nat) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7605903601369376409392542387904087600) ec53842_526_1_3169 (ec53842_526_1_6537 s) (ec53842_526_1_8778 s B)

@[reducible] noncomputable def ec53842_526_1_8806 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7605903601369376409392542387904908800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7605903601369376409392542387904908800) ec53842_526_1_2889) :=
  fun (s : Nat) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7605903601369376409392542387904908800) ec53842_526_1_2889 (ec53842_526_1_6772 s) (ec53842_526_1_8772 s B)

@[reducible] noncomputable def ec53842_526_1_8809 :
    Nat → Real → (b : Type) → Fintype b → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (s : Nat) (B : Real) (b : Type) (inst : Fintype b) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 950737950171172051174067798566509800) ec53842_526_1_3103 (ec53842_526_1_8786 s B b inst)

@[reducible] noncomputable def ec53842_526_1_8811 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2701680341736413912086309326251636300) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2701680341736413912086309326251636300) ec53842_526_1_2964) :=
  fun (s : Nat) (p : Nat.Primes) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2701680341736413912086309326251636300) ec53842_526_1_2964 (ec53842_526_1_7266 s p) (ec53842_526_1_8744 s p)

@[reducible] noncomputable def ec53842_526_1_8816 :
    Nat → Nat.Primes → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25961484292674138144059878005349298999600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25961484292674138144059878005349298999600) ec53842_526_1_2863) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25961484292674138144059878005349298999600) ec53842_526_1_2863 (ec53842_526_1_6717 s) (ec53842_526_1_8777 s p B)

@[reducible] noncomputable def ec53842_526_1_8828 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7605903601369376409392542387904087600) ec53842_526_1_3327 (ec53842_526_1_8796 s B)

@[reducible] noncomputable def ec53842_526_1_8844 :
    Nat → Nat.Primes → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25961484292674138144059878005349298999600) ec53842_526_1_2949 (ec53842_526_1_8816 s p B)

@[reducible] noncomputable def ec53842_526_1_8859 :
    Nat → Nat.Primes → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 571152654438831039169317316117685443333600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 571152654438831039169317316117685443333600) ec53842_526_1_2763) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 571152654438831039169317316117685443333600) ec53842_526_1_2763 (ec53842_526_1_7346 s p) (ec53842_526_1_8769 s p B)

@[reducible] noncomputable def ec53842_526_1_8860 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 118842243771396506396758474870001600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 118842243771396506396758474870001600) ec53842_526_1_2868) :=
  fun (s : Nat) (p : Nat.Primes) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 118842243771396506396758474870001600) ec53842_526_1_2868 (ec53842_526_1_6922 s p) (ec53842_526_1_8785 s p)

@[reducible] noncomputable def ec53842_526_1_8861 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7605903601369376409392542387904908800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7605903601369376409392542387904908800) ec53842_526_1_2939) :=
  fun (s : Nat) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7605903601369376409392542387904908800) ec53842_526_1_2939 (ec53842_526_1_6760 s) (ec53842_526_1_8806 s B)

@[reducible] noncomputable def ec53842_526_1_8863 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2701680341736413912086309326251636300) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2701680341736413912086309326251636300) ec53842_526_1_3116) :=
  fun (s : Nat) (p : Nat.Primes) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2701680341736413912086309326251636300) ec53842_526_1_3116 (ec53842_526_1_6987 s p) (ec53842_526_1_8811 s p)

@[reducible] noncomputable def ec53842_526_1_8864 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 118842243771396506396758474870001600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 118842243771396506396758474870001600) ec53842_526_1_2970) :=
  fun (s : Nat) (p : Nat.Primes) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 118842243771396506396758474870001600) ec53842_526_1_2970 ec53842_526_1_1804 (ec53842_526_1_8860 s p)

@[reducible] noncomputable def ec53842_526_1_8865 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 494383734089009466610515255009216960) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 494383734089009466610515255009216960) ec53842_526_1_2878) :=
  fun (s : Nat) (p : Nat.Primes) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 494383734089009466610515255009216960) ec53842_526_1_2878 (ec53842_526_1_7281 s p) (ec53842_526_1_8782 s p)

@[reducible] noncomputable def ec53842_526_1_8871 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 494383734089009466610515255009216960) ec53842_526_1_2987 (ec53842_526_1_8865 s p)

@[reducible] noncomputable def ec53842_526_1_8875 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7605903601369376409392542387904908800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7605903601369376409392542387904908800) ec53842_526_1_3130) :=
  fun (s : Nat) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7605903601369376409392542387904908800) ec53842_526_1_3130 (ec53842_526_1_6537 s) (ec53842_526_1_8861 s B)

@[reducible] noncomputable def ec53842_526_1_8877 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2701680341736413912086309326251636300) ec53842_526_1_3191 (ec53842_526_1_8863 s p)

@[reducible] noncomputable def ec53842_526_1_8893 :
    Nat → Nat.Primes → (b : Type) → Fintype b → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4401568460319631897754735851913885018459400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_2865) :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_2865 (ec53842_526_1_7266 s p) (ec53842_526_1_8788 s p b inst)

@[reducible] noncomputable def ec53842_526_1_8900 :
    Nat → Nat.Primes → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 571152654438831039169317316117685443333600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 571152654438831039169317316117685443333600) ec53842_526_1_2837) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 571152654438831039169317316117685443333600) ec53842_526_1_2837 (ec53842_526_1_6932 s) (ec53842_526_1_8859 s p B)

@[reducible] noncomputable def ec53842_526_1_8902 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7605903601369376409392542387904908800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7605903601369376409392542387904908800) ec53842_526_1_3198) :=
  fun (s : Nat) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7605903601369376409392542387904908800) ec53842_526_1_3198 (ec53842_526_1_6728 s) (ec53842_526_1_8875 s B)

@[reducible] noncomputable def ec53842_526_1_8903 :
    Nat → Nat.Primes → (b : Type) → Fintype b → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4401568460319631897754735851913885018459400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_3022) :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_3022 (ec53842_526_1_6679 s) (ec53842_526_1_8893 s p b inst)

@[reducible] noncomputable def ec53842_526_1_8910 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 118842243771396506396758474870001600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 118842243771396506396758474870001600) ec53842_526_1_3126) :=
  fun (s : Nat) (p : Nat.Primes) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 118842243771396506396758474870001600) ec53842_526_1_3126 (ec53842_526_1_7346 s p) (ec53842_526_1_8864 s p)

@[reducible] noncomputable def ec53842_526_1_8911 :
    Nat → Nat.Primes → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 571152654438831039169317316117685443333600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 571152654438831039169317316117685443333600) ec53842_526_1_2942) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 571152654438831039169317316117685443333600) ec53842_526_1_2942 (ec53842_526_1_6922 s p) (ec53842_526_1_8900 s p B)

@[reducible] noncomputable def ec53842_526_1_8912 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7605903601369376409392542387904908800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7605903601369376409392542387904908800) ec53842_526_1_3310) :=
  fun (s : Nat) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7605903601369376409392542387904908800) ec53842_526_1_3310 (ec53842_526_1_6721 s) (ec53842_526_1_8902 s B)

@[reducible] noncomputable def ec53842_526_1_8913 :
    Nat → Nat.Primes → (b : Type) → Fintype b → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4401568460319631897754735851913885018459400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_3092) :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_3092 (ec53842_526_1_6885 b inst) (ec53842_526_1_8903 s p b inst)

@[reducible] noncomputable def ec53842_526_1_8917 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 118842243771396506396758474870001600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 118842243771396506396758474870001600) ec53842_526_1_3237) :=
  fun (s : Nat) (p : Nat.Primes) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 118842243771396506396758474870001600) ec53842_526_1_3237 (ec53842_526_1_6932 s) (ec53842_526_1_8910 s p)

@[reducible] noncomputable def ec53842_526_1_8918 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7605903601369376409392542387904908800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7605903601369376409392542387904908800) ec53842_526_1_3426) :=
  fun (s : Nat) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7605903601369376409392542387904908800) ec53842_526_1_3426 (ec53842_526_1_6862 s) (ec53842_526_1_8912 s B)

@[reducible] noncomputable def ec53842_526_1_8919 :
    Nat → Nat.Primes → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 571152654438831039169317316117685443333600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 571152654438831039169317316117685443333600) ec53842_526_1_3062) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 571152654438831039169317316117685443333600) ec53842_526_1_3062 (ec53842_526_1_6987 s p) (ec53842_526_1_8911 s p B)

@[reducible] noncomputable def ec53842_526_1_8920 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7605903601369376409392542387904908800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7605903601369376409392542387904908800) ec53842_526_1_3483) :=
  fun (s : Nat) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7605903601369376409392542387904908800) ec53842_526_1_3483 ec53842_526_1_1804 (ec53842_526_1_8918 s B)

@[reducible] noncomputable def ec53842_526_1_8925 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 118842243771396506396758474870001600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 118842243771396506396758474870001600) ec53842_526_1_3303) :=
  fun (s : Nat) (p : Nat.Primes) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 118842243771396506396758474870001600) ec53842_526_1_3303 (ec53842_526_1_6659 s) (ec53842_526_1_8917 s p)

@[reducible] noncomputable def ec53842_526_1_8926 :
    Nat → Nat.Primes → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 571152654438831039169317316117685443333600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 571152654438831039169317316117685443333600) ec53842_526_1_3167) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 571152654438831039169317316117685443333600) ec53842_526_1_3167 (ec53842_526_1_6659 s) (ec53842_526_1_8919 s p B)

@[reducible] noncomputable def ec53842_526_1_8931 :
    Nat → Nat.Primes → (b : Type) → Fintype b → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4401568460319631897754735851913885018459400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_3208) :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_3208 (ec53842_526_1_7347 s p) (ec53842_526_1_8913 s p b inst)

@[reducible] noncomputable def ec53842_526_1_8932 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7605903601369376409392542387904908800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7605903601369376409392542387904908800) ec53842_526_1_3588) :=
  fun (s : Nat) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7605903601369376409392542387904908800) ec53842_526_1_3588 (ec53842_526_1_6634 s) (ec53842_526_1_8920 s B)

@[reducible] noncomputable def ec53842_526_1_8933 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 118842243771396506396758474870001600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 118842243771396506396758474870001600) ec53842_526_1_3417) :=
  fun (s : Nat) (p : Nat.Primes) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 118842243771396506396758474870001600) ec53842_526_1_3417 (ec53842_526_1_6678 s) (ec53842_526_1_8925 s p)

@[reducible] noncomputable def ec53842_526_1_8934 :
    Nat → Nat.Primes → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 571152654438831039169317316117685443333600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 571152654438831039169317316117685443333600) ec53842_526_1_3321) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 571152654438831039169317316117685443333600) ec53842_526_1_3321 (ec53842_526_1_6678 s) (ec53842_526_1_8926 s p B)

@[reducible] noncomputable def ec53842_526_1_8935 :
    Nat → Nat.Primes → (b : Type) → Fintype b → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4401568460319631897754735851913885018459400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_3281) :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_3281 (ec53842_526_1_6483 s) (ec53842_526_1_8931 s p b inst)

@[reducible] noncomputable def ec53842_526_1_8938 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7605903601369376409392542387904908800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7605903601369376409392542387904908800) ec53842_526_1_3620) :=
  fun (s : Nat) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7605903601369376409392542387904908800) ec53842_526_1_3620 (ec53842_526_1_6790 s) (ec53842_526_1_8932 s B)

@[reducible] noncomputable def ec53842_526_1_8941 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7605903601369376409392542387904908800) ec53842_526_1_3758 (ec53842_526_1_8938 s B)

@[reducible] noncomputable def ec53842_526_1_8947 :
    Nat → Nat.Primes → (b : Type) → Fintype b → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4401568460319631897754735851913885018459400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_3398) :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_3398 (ec53842_526_1_6569 b inst) (ec53842_526_1_8935 s p b inst)

@[reducible] noncomputable def ec53842_526_1_8959 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 118842243771396506396758474870001600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 118842243771396506396758474870001600) ec53842_526_1_3497) :=
  fun (s : Nat) (p : Nat.Primes) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 118842243771396506396758474870001600) ec53842_526_1_3497 (ec53842_526_1_6868 s) (ec53842_526_1_8933 s p)

@[reducible] noncomputable def ec53842_526_1_8967 :
    Nat → Nat.Primes → (b : Type) → Fintype b → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4401568460319631897754735851913885018459400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_3453) :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_3453 (ec53842_526_1_6753 s) (ec53842_526_1_8947 s p b inst)

@[reducible] noncomputable def ec53842_526_1_8969 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 118842243771396506396758474870001600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 118842243771396506396758474870001600) ec53842_526_1_3548) :=
  fun (s : Nat) (p : Nat.Primes) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 118842243771396506396758474870001600) ec53842_526_1_3548 (ec53842_526_1_6687 s) (ec53842_526_1_8959 s p)

@[reducible] noncomputable def ec53842_526_1_8971 :
    Nat → Nat.Primes → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 571152654438831039169317316117685443333600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 571152654438831039169317316117685443333600) ec53842_526_1_3414) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 571152654438831039169317316117685443333600) ec53842_526_1_3414 (ec53842_526_1_7347 s p) (ec53842_526_1_8934 s p B)

@[reducible] noncomputable def ec53842_526_1_8979 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 118842243771396506396758474870001600) ec53842_526_1_3596 (ec53842_526_1_8969 s p)

@[reducible] noncomputable def ec53842_526_1_8995 :
    Nat → Nat.Primes → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 571152654438831039169317316117685443333600) ec53842_526_1_3477 (ec53842_526_1_8971 s p B)

@[reducible] noncomputable def ec53842_526_1_9012 :
    Nat → Nat.Primes → (b : Type) → Fintype b → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4401568460319631897754735851913885018459400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_3539) :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_3539 (ec53842_526_1_7156 s b inst) (ec53842_526_1_8967 s p b inst)

@[reducible] noncomputable def ec53842_526_1_9021 :
    Nat → Nat.Primes → (b : Type) → Fintype b → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4401568460319631897754735851913885018459400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_3653) :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_3653 (ec53842_526_1_6803 b inst) (ec53842_526_1_9012 s p b inst)

@[reducible] noncomputable def ec53842_526_1_9033 :
    Nat → Nat.Primes → (b : Type) → Fintype b → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4401568460319631897754735851913885018459400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_3700) :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_3700 (ec53842_526_1_7172 s b inst) (ec53842_526_1_9021 s p b inst)

@[reducible] noncomputable def ec53842_526_1_9035 :
    Nat → Nat.Primes → (b : Type) → Fintype b → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4401568460319631897754735851913885018459400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_3855) :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_3855 ec53842_526_1_1804 (ec53842_526_1_9033 s p b inst)

@[reducible] noncomputable def ec53842_526_1_9039 :
    Nat → Nat.Primes → (b : Type) → Fintype b → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4401568460319631897754735851913885018459400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_3901) :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_3901 (ec53842_526_1_6789 s) (ec53842_526_1_9035 s p b inst)

@[reducible] noncomputable def ec53842_526_1_9048 :
    Nat → Nat.Primes → (b : Type) → Fintype b → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4401568460319631897754735851913885018459400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_3954) :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_3954 (ec53842_526_1_7346 s p) (ec53842_526_1_9039 s p b inst)

@[reducible] noncomputable def ec53842_526_1_9056 :
    Nat → Nat.Primes → (b : Type) → Fintype b → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4401568460319631897754735851913885018459400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_4048) :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_4048 (ec53842_526_1_6932 s) (ec53842_526_1_9048 s p b inst)

@[reducible] noncomputable def ec53842_526_1_9059 :
    Nat → Nat.Primes → (b : Type) → Fintype b → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4401568460319631897754735851913885018459400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_4084) :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_4084 (ec53842_526_1_6646 b inst) (ec53842_526_1_9056 s p b inst)

@[reducible] noncomputable def ec53842_526_1_9062 :
    Nat → Nat.Primes → (b : Type) → Fintype b → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4401568460319631897754735851913885018459400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_4154) :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_4154 (ec53842_526_1_6728 s) (ec53842_526_1_9059 s p b inst)

@[reducible] noncomputable def ec53842_526_1_9064 :
    Nat → Nat.Primes → (b : Type) → Fintype b → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4401568460319631897754735851913885018459400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_4214) :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_4214 (ec53842_526_1_6721 s) (ec53842_526_1_9062 s p b inst)

@[reducible] noncomputable def ec53842_526_1_9073 :
    Nat → Nat.Primes → (b : Type) → Fintype b → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4401568460319631897754735851913885018459400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_4288) :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_4288 (ec53842_526_1_6922 s p) (ec53842_526_1_9064 s p b inst)

@[reducible] noncomputable def ec53842_526_1_9080 :
    Nat → Nat.Primes → (b : Type) → Fintype b → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4401568460319631897754735851913885018459400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_4340) :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_4340 (ec53842_526_1_6987 s p) (ec53842_526_1_9073 s p b inst)

@[reducible] noncomputable def ec53842_526_1_9081 :
    Nat → Nat.Primes → (b : Type) → Fintype b → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4401568460319631897754735851913885018459400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_4383) :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_4383 ec53842_526_1_364 (ec53842_526_1_9080 s p b inst)

@[reducible] noncomputable def ec53842_526_1_9084 :
    Nat → Nat.Primes → (b : Type) → Fintype b → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (s : Nat) (p : Nat.Primes) (b : Type) (inst : Fintype b) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4401568460319631897754735851913885018459400) ec53842_526_1_4466 (ec53842_526_1_9081 s p b inst)

@[reducible] noncomputable def ec53842_526_1_10051 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) ec53842_526_1_110) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_7466 s B

@[reducible] noncomputable def ec53842_526_1_10052 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) (nat_lit 1)) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_7119 s B

@[reducible] noncomputable def ec53842_526_1_10057 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) ec53842_526_1_830) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_7939 s B

@[reducible] noncomputable def ec53842_526_1_10059 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) ec53842_526_1_703) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_7852 s B

@[reducible] noncomputable def ec53842_526_1_10061 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) ec53842_526_1_455) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_7696 s B

@[reducible] noncomputable def ec53842_526_1_10065 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8033 s B

@[reducible] noncomputable def ec53842_526_1_10068 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) ec53842_526_1_203) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_7560 s B

@[reducible] noncomputable def ec53842_526_1_10886 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 198070406285660843994597457926556200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 198070406285660843994597457926556200) ec53842_526_1_1300) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8039 s B

@[reducible] noncomputable def ec53842_526_1_10957 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 316912650057057350391355958890400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 316912650057057350391355958890400) ec53842_526_1_1501) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8157 s B

@[reducible] noncomputable def ec53842_526_1_11024 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) (nat_lit 1)) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_7511 s B

@[reducible] noncomputable def ec53842_526_1_11030 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 475368975085586025587033899021110800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 475368975085586025587033899021110800) ec53842_526_1_1532) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8368 s B

@[reducible] noncomputable def ec53842_526_1_11033 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) ec53842_526_1_110) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_7606 s B

@[reducible] noncomputable def ec53842_526_1_11036 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8049 s B

@[reducible] noncomputable def ec53842_526_1_11054 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) ec53842_526_1_110) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_11033 s B

@[reducible] noncomputable def ec53842_526_1_11058 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) (nat_lit 1)) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_11024 s B

@[reducible] noncomputable def ec53842_526_1_11069 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 475368975085586025587033899021110800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 475368975085586025587033899021110800) ec53842_526_1_1532) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_11030 s B

@[reducible] noncomputable def ec53842_526_1_11078 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_11036 s B

@[reducible] noncomputable def ec53842_526_1_11125 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9550513974955570480696532803200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9550513974955570480696532803200) ec53842_526_1_1075) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_7990 s p

@[reducible] noncomputable def ec53842_526_1_11141 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1038459371706965525762395120218935400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1038459371706965525762395120218935400) ec53842_526_1_1394) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8091 s p

@[reducible] noncomputable def ec53842_526_1_11147 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1038459371706965525762395120218935400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1038459371706965525762395120218935400) ec53842_526_1_1586) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8180 s p

@[reducible] noncomputable def ec53842_526_1_11162 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8505 s p

@[reducible] noncomputable def ec53842_526_1_11165 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 23643642967101374839131786929836025446500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23643642967101374839131786929836025446500) ec53842_526_1_443) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_7694 s p

@[reducible] noncomputable def ec53842_526_1_11167 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1038459371706965525762395120218935400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1038459371706965525762395120218935400) ec53842_526_1_2173) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8669 s p

@[reducible] noncomputable def ec53842_526_1_11179 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 494383734089009466610515255009216960) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 494383734089009466610515255009216960) ec53842_526_1_1751) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8413 s p

@[reducible] noncomputable def ec53842_526_1_11192 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_7099 s B

@[reducible] noncomputable def ec53842_526_1_11194 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_7578 s B

@[reducible] noncomputable def ec53842_526_1_11195 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec53842_526_1_94) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_7460 s B

@[reducible] noncomputable def ec53842_526_1_11207 :
    Nat → (b : Type) → Fintype b → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 950737950171172051174067798566509800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 950737950171172051174067798566509800) ec53842_526_1_1734) :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8416 s b inst

@[reducible] noncomputable def ec53842_526_1_11226 :
    Nat → Real → (b : Type) → Fintype b → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 950737950171172051174067798566509800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 950737950171172051174067798566509800) ec53842_526_1_2042) :=
  fun (s : Nat) (B : Real) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8587 s B b inst

@[reducible] noncomputable def ec53842_526_1_11246 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 967140655691703339817371601500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 967140655691703339817371601500) ec53842_526_1_1332) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_7993 s p

@[reducible] noncomputable def ec53842_526_1_11327 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12980583690011919650772781861921947648100) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12980583690011919650772781861921947648100) ec53842_526_1_278) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_7321 s p

@[reducible] noncomputable def ec53842_526_1_11337 :
    Nat → Nat.Primes → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5711526544388310391693173161176848664212) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5711526544388310391693173161176848664212) ec53842_526_1_243) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_7611 s p B

@[reducible] noncomputable def ec53842_526_1_11341 :
    Nat → Nat.Primes → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5711526544388310391693173161176848664212) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5711526544388310391693173161176848664212) ec53842_526_1_1186) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_8208 s p B

@[reducible] noncomputable def ec53842_526_1_11363 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12980583690011919650772781861921947648100) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12980583690011919650772781861921947648100) ec53842_526_1_278) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_11327 s p

@[reducible] noncomputable def ec53842_526_1_11375 :
    Nat → Nat.Primes → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5711526544388310391693173161176848664212) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5711526544388310391693173161176848664212) ec53842_526_1_243) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_11337 s p B

@[reducible] noncomputable def ec53842_526_1_11380 :
    Nat → Nat.Primes → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5711526544388310391693173161176848664212) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5711526544388310391693173161176848664212) ec53842_526_1_1186) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_11341 s p B

@[reducible] noncomputable def ec53842_526_1_11404 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2417730746647296886625948830100) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2417730746647296886625948830100) ec53842_526_1_801) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_7721 s p

namespace Engine

@[reducible] noncomputable def ec53842_1252_1_3 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2374304925357441124) (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_8 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5802843934150220033556480052) (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_9 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5270916573519783202004673083600) (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_10 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12237074405596107417229885440004) (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_13 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10883591223599295816002223550863929053282304) (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_16 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32) (nat_lit 1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 32) (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_23 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13611192907819111256651340604668876161527200) (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_27 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 52612451669628661686064993776) (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_30 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12582916) (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_31 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2140871539058939821703489597506278540679053312) (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_35 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 872305872233851041640412622529441223911200) (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_40 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4718596) (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_55 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3486039150627630854304923914368) (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_56 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 217780714829400616626524188132486102384640) (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_58 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 169249614746048084468043740) (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_59 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 168363582464) (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_62 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_63 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21778071482940056827133360095977692463108) (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_68 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278458516699086880) (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_69 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_76 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 190658605344196358897279427811492541235300) (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_77 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2369494606444673182552559486000) (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_78 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19342813113834066796347696) (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_83 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 653336699970331114869681998042718005170274304) (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_84 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 380295175232765542011110737314156) (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_85 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_89 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (nat_lit 1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_90 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14458752802590964930269699481200) (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_91 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_92 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10128528054038388995581923219210440) (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_94 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 158456325028528675049646850108) (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_97 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83888720) (nat_lit 1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83888720) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83888720) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 83888720) (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_99 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 332306998941393264965510945419558916) (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_101 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20615485181679236) (nat_lit 1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20615485181679236) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20615485181679236) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20615485181679236) (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_102 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2535301200335566221169387690360832100) (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_105 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83369143549551913809252967399098625141191480000) (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_110 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 316912650057057350099293700140) (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_111 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1352) (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_114 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1208925819614629174771724000) (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_115 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1773580496000225252146077836982722630556514133200) (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_119 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1208925819614629174771719000800) (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_120 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_122 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8388872) (nat_lit 1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8388872) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8388872) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8388872) (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_123 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7229376401295482465134849740800) (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_126 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1267650598173055508220557280457523300) (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_130 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40) (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_132 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4) (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_133 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_134 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 142750238123025875016552055780012) (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_136 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8) (nat_lit 1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_141 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) (nat_lit 1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24) (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_144 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8388872) (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_145 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 190147590034234410059578714750996) (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_150 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_159 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_163 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32) (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_167 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 316912650057057350099298156548) (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_168 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20763508359450288047528906652204634295600) (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_169 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3600127704648171500445806374896543088) (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_170 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 517201444892498625819050619845012173948) (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_171 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1951035452224365405039452209157621699911154500) (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_172 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 49000660836615138741013749567003868790784) (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_177 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20615485181679236) (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_182 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2535301200335566221169387691409408100) (nat_lit 1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2535301200335566221169387691409408100) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2535301200335566221169387691409408100) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2535301200335566221169387691409408100) (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_186 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 126752383275035493939602143762186440) (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_187 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4792181948952390048795074340884) (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_195 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2535301200335566221169387691409408100) (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_196 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2319450368) (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_200 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 872305872233851041640412622529434379904500) (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_201 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 804) (nat_lit 1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 804) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 804) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 804) (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_203 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2176066475306332514589087402000) (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_204 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 950737949639244690543631748020317560) (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_205 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 33849922949209616893608014800) (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_211 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 317544) (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_212 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1208925819614629174771719000800) (nat_lit 1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1208925819614629174771719000800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1208925819614629174771719000800) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1208925819614629174771719000800) (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_217 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 549756076036) (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_223 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3236) (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_224 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_225 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (nat_lit 1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_226 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3310089766545638466850400064921246918579400) (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_228 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 158456325028528675049646850008) (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_231 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278458516699086852) (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_232 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17430195753138154255461384170110996) (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_237 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 148) (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_240 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6247538564456075083043115016763868285252403200) (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_241 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_243 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26296400) (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_244 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 676) (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_245 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 136) (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_253 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22817686625591736935594303684628) (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_255 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14197686721937199277890067391448208508) (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_262 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 120892581961462917480172400) (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_264 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3912) (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_266 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1426102089553479618244409426084) (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_268 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5444517870734991237192767348376622333972) (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_270 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 435213295061266502917818636) (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_274 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 332124457259796103210141292332006181200) (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_277 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 116307449626109512305959039778160291577876) (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_279 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 316907814353778891874657632272) (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_284 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_285 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11968365614184828830239969700) (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_288 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 332124457259796103210141292332005772000) (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_293 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4) (nat_lit 1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4) (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_299 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 87150978765690771357622953620276300) (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_302 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3486039150627630854305293009280) (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_306 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4352132950612665029178174806400) (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_313 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48357032784585166946304120) (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_314 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 804) (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_315 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83888720) (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_316 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2901421967075110019452115606000) (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_318 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 311537811512089657728718793760513196052) (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_319 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2176066475306332514589087402400) (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_322 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2535301200335566221169387690465689700) (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_346 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12582916) ec53842_1252_1_30

@[reducible] noncomputable def ec53842_1252_1_347 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 950737949639244690543631748020317560) ec53842_1252_1_204

@[reducible] noncomputable def ec53842_1252_1_350 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2374304925357441124) ec53842_1252_1_3

@[reducible] noncomputable def ec53842_1252_1_351 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3486039150627630854304923914368) ec53842_1252_1_55

@[reducible] noncomputable def ec53842_1252_1_353 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) ec53842_1252_1_241

@[reducible] noncomputable def ec53842_1252_1_356 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32) ec53842_1252_1_163

@[reducible] noncomputable def ec53842_1252_1_357 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 190658605344196358897279427811492541235300) ec53842_1252_1_76

@[reducible] noncomputable def ec53842_1252_1_358 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 435213295061266502917818636) ec53842_1252_1_270

@[reducible] noncomputable def ec53842_1252_1_360 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 316912650057057350099293700140) ec53842_1252_1_110

@[reducible] noncomputable def ec53842_1252_1_362 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2176066475306332514589087402000) ec53842_1252_1_203

@[reducible] noncomputable def ec53842_1252_1_364 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 311537811512089657728718793760513196052) ec53842_1252_1_318

@[reducible] noncomputable def ec53842_1252_1_367 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83369143549551913809252967399098625141191480000) ec53842_1252_1_105

@[reducible] noncomputable def ec53842_1252_1_374 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3600127704648171500445806374896543088) ec53842_1252_1_169

@[reducible] noncomputable def ec53842_1252_1_375 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 332306998941393264965510945419558916) ec53842_1252_1_99

@[reducible] noncomputable def ec53842_1252_1_377 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) ec53842_1252_1_91

@[reducible] noncomputable def ec53842_1252_1_378 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) ec53842_1252_1_85

@[reducible] noncomputable def ec53842_1252_1_380 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 33849922949209616893608014800) ec53842_1252_1_205

@[reducible] noncomputable def ec53842_1252_1_385 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4792181948952390048795074340884) ec53842_1252_1_187

@[reducible] noncomputable def ec53842_1252_1_387 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) ec53842_1252_1_150

@[reducible] noncomputable def ec53842_1252_1_388 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 804) ec53842_1252_1_314 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 804) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 804) ec53842_1252_1_314) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 804) ec53842_1252_1_314

@[reducible] noncomputable def ec53842_1252_1_389 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17430195753138154255461384170110996) ec53842_1252_1_232

@[reducible] noncomputable def ec53842_1252_1_392 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3236) ec53842_1252_1_223

@[reducible] noncomputable def ec53842_1252_1_393 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 142750238123025875016552055780012) ec53842_1252_1_134

@[reducible] noncomputable def ec53842_1252_1_395 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 316907814353778891874657632272) ec53842_1252_1_279

@[reducible] noncomputable def ec53842_1252_1_396 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26296400) ec53842_1252_1_243

@[reducible] noncomputable def ec53842_1252_1_397 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8388872) ec53842_1252_1_144 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8388872) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8388872) ec53842_1252_1_144) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8388872) ec53842_1252_1_144

@[reducible] noncomputable def ec53842_1252_1_398 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 332124457259796103210141292332006181200) ec53842_1252_1_274

@[reducible] noncomputable def ec53842_1252_1_399 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 317544) ec53842_1252_1_211

@[reducible] noncomputable def ec53842_1252_1_400 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 120892581961462917480172400) ec53842_1252_1_262

@[reducible] noncomputable def ec53842_1252_1_401 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6247538564456075083043115016763868285252403200) ec53842_1252_1_240

@[reducible] noncomputable def ec53842_1252_1_404 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278458516699086852) ec53842_1252_1_231

@[reducible] noncomputable def ec53842_1252_1_406 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83888720) ec53842_1252_1_315

@[reducible] noncomputable def ec53842_1252_1_408 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3486039150627630854305293009280) ec53842_1252_1_302

@[reducible] noncomputable def ec53842_1252_1_409 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40) ec53842_1252_1_130

@[reducible] noncomputable def ec53842_1252_1_410 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 136) ec53842_1252_1_245

@[reducible] noncomputable def ec53842_1252_1_413 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 517201444892498625819050619845012173948) ec53842_1252_1_170

@[reducible] noncomputable def ec53842_1252_1_414 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 49000660836615138741013749567003868790784) ec53842_1252_1_172

@[reducible] noncomputable def ec53842_1252_1_416 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2369494606444673182552559486000) ec53842_1252_1_77

@[reducible] noncomputable def ec53842_1252_1_417 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2319450368) ec53842_1252_1_196

@[reducible] noncomputable def ec53842_1252_1_418 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 116307449626109512305959039778160291577876) ec53842_1252_1_277

@[reducible] noncomputable def ec53842_1252_1_420 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) ec53842_1252_1_224

@[reducible] noncomputable def ec53842_1252_1_421 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2369494606444673182552559486000) ec53842_1252_1_77 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2369494606444673182552559486000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2369494606444673182552559486000) ec53842_1252_1_77) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2369494606444673182552559486000) ec53842_1252_1_77

@[reducible] noncomputable def ec53842_1252_1_422 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 158456325028528675049646850008) ec53842_1252_1_228

@[reducible] noncomputable def ec53842_1252_1_424 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 169249614746048084468043740) ec53842_1252_1_58

@[reducible] noncomputable def ec53842_1252_1_425 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 11968365614184828830239969700) ec53842_1252_1_285 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 11968365614184828830239969700) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11968365614184828830239969700) ec53842_1252_1_285) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 11968365614184828830239969700) ec53842_1252_1_285

@[reducible] noncomputable def ec53842_1252_1_427 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2535301200335566221169387691409408100) ec53842_1252_1_195 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2535301200335566221169387691409408100) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2535301200335566221169387691409408100) ec53842_1252_1_195) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2535301200335566221169387691409408100) ec53842_1252_1_195

@[reducible] noncomputable def ec53842_1252_1_433 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4718596) ec53842_1252_1_40 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4718596) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4718596) ec53842_1252_1_40) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4718596) ec53842_1252_1_40

@[reducible] noncomputable def ec53842_1252_1_434 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 120892581961462917480172400) ec53842_1252_1_262 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 120892581961462917480172400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 120892581961462917480172400) ec53842_1252_1_262) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 120892581961462917480172400) ec53842_1252_1_262

@[reducible] noncomputable def ec53842_1252_1_435 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) ec53842_1252_1_85 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) ec53842_1252_1_85) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4194308) ec53842_1252_1_85

@[reducible] noncomputable def ec53842_1252_1_440 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) ec53842_1252_1_120

@[reducible] noncomputable def ec53842_1252_1_442 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 87150978765690771357622953620276300) ec53842_1252_1_299

@[reducible] noncomputable def ec53842_1252_1_443 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 316912650057057350099298156548) ec53842_1252_1_167

@[reducible] noncomputable def ec53842_1252_1_444 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 168363582464) ec53842_1252_1_59

@[reducible] noncomputable def ec53842_1252_1_445 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32) ec53842_1252_1_163 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32) ec53842_1252_1_163) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 32) ec53842_1252_1_163

@[reducible] noncomputable def ec53842_1252_1_446 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4352132950612665029178174806400) ec53842_1252_1_306

@[reducible] noncomputable def ec53842_1252_1_447 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 158456325028528675049646850008) ec53842_1252_1_228 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 158456325028528675049646850008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 158456325028528675049646850008) ec53842_1252_1_228) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 158456325028528675049646850008) ec53842_1252_1_228

@[reducible] noncomputable def ec53842_1252_1_450 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22817686625591736935594303684628) ec53842_1252_1_253

@[reducible] noncomputable def ec53842_1252_1_451 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4456456) ec53842_1252_1_241 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4456456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) ec53842_1252_1_241) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4456456) ec53842_1252_1_241

@[reducible] noncomputable def ec53842_1252_1_454 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 311537811512089657728718793760513196052) ec53842_1252_1_318 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 311537811512089657728718793760513196052) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 311537811512089657728718793760513196052) ec53842_1252_1_318) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 311537811512089657728718793760513196052) ec53842_1252_1_318

@[reducible] noncomputable def ec53842_1252_1_459 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20763508359450288047528906652204634295600) ec53842_1252_1_168

@[reducible] noncomputable def ec53842_1252_1_460 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1951035452224365405039452209157621699911154500) ec53842_1252_1_171

@[reducible] noncomputable def ec53842_1252_1_461 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14458752802590964930269699481200) ec53842_1252_1_90 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14458752802590964930269699481200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14458752802590964930269699481200) ec53842_1252_1_90) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14458752802590964930269699481200) ec53842_1252_1_90

@[reducible] noncomputable def ec53842_1252_1_462 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1267650598173055508220557280457523300) ec53842_1252_1_126

@[reducible] noncomputable def ec53842_1252_1_463 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 190147590034234410059578714750996) ec53842_1252_1_145

@[reducible] noncomputable def ec53842_1252_1_464 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec53842_1252_1_69

@[reducible] noncomputable def ec53842_1252_1_465 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 872305872233851041640412622529434379904500) ec53842_1252_1_200

@[reducible] noncomputable def ec53842_1252_1_468 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) ec53842_1252_1_159

@[reducible] noncomputable def ec53842_1252_1_469 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1426102089553479618244409426084) ec53842_1252_1_266

@[reducible] noncomputable def ec53842_1252_1_470 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14458752802590964930269699481200) ec53842_1252_1_90

@[reducible] noncomputable def ec53842_1252_1_473 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11968365614184828830239969700) ec53842_1252_1_285

@[reducible] noncomputable def ec53842_1252_1_475 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2901421967075110019452115606000) ec53842_1252_1_316 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2901421967075110019452115606000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2901421967075110019452115606000) ec53842_1252_1_316) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2901421967075110019452115606000) ec53842_1252_1_316

@[reducible] noncomputable def ec53842_1252_1_476 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3912) ec53842_1252_1_264

@[reducible] noncomputable def ec53842_1252_1_477 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2176066475306332514589087402400) ec53842_1252_1_319

@[reducible] noncomputable def ec53842_1252_1_480 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5270916573519783202004673083600) ec53842_1252_1_9

@[reducible] noncomputable def ec53842_1252_1_488 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13611192907819111256651340604668876161527200) ec53842_1252_1_23

@[reducible] noncomputable def ec53842_1252_1_489 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10883591223599295816002223550863929053282304) ec53842_1252_1_13

@[reducible] noncomputable def ec53842_1252_1_491 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4835703278458516699086852) ec53842_1252_1_231 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4835703278458516699086852) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278458516699086852) ec53842_1252_1_231) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4835703278458516699086852) ec53842_1252_1_231

@[reducible] noncomputable def ec53842_1252_1_492 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4718596) ec53842_1252_1_40

@[reducible] noncomputable def ec53842_1252_1_493 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8388872) ec53842_1252_1_144

@[reducible] noncomputable def ec53842_1252_1_494 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 380295175232765542011110737314156) ec53842_1252_1_84

@[reducible] noncomputable def ec53842_1252_1_495 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 653336699970331114869681998042718005170274304) ec53842_1252_1_83

@[reducible] noncomputable def ec53842_1252_1_500 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1208925819614629174771719000800) ec53842_1252_1_119

@[reducible] noncomputable def ec53842_1252_1_501 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2535301200335566221169387690465689700) ec53842_1252_1_322

@[reducible] noncomputable def ec53842_1252_1_504 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2535301200335566221169387691409408100) ec53842_1252_1_195

@[reducible] noncomputable def ec53842_1252_1_505 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) ec53842_1252_1_284

@[reducible] noncomputable def ec53842_1252_1_506 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_115

@[reducible] noncomputable def ec53842_1252_1_508 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 872305872233851041640412622529441223911200) ec53842_1252_1_35

@[reducible] noncomputable def ec53842_1252_1_509 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) ec53842_1252_1_150 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) ec53842_1252_1_150) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) ec53842_1252_1_150

@[reducible] noncomputable def ec53842_1252_1_510 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 549756076036) ec53842_1252_1_217 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 549756076036) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 549756076036) ec53842_1252_1_217) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 549756076036) ec53842_1252_1_217

@[reducible] noncomputable def ec53842_1252_1_511 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) ec53842_1252_1_69 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec53842_1252_1_69) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) ec53842_1252_1_69

@[reducible] noncomputable def ec53842_1252_1_512 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 148) ec53842_1252_1_237

@[reducible] noncomputable def ec53842_1252_1_516 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2140871539058939821703489597506278540679053312) ec53842_1252_1_31

@[reducible] noncomputable def ec53842_1252_1_519 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec53842_1252_1_62

@[reducible] noncomputable def ec53842_1252_1_521 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2535301200335566221169387690360832100) ec53842_1252_1_102

@[reducible] noncomputable def ec53842_1252_1_523 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) ec53842_1252_1_159 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) ec53842_1252_1_159) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24) ec53842_1252_1_159

@[reducible] noncomputable def ec53842_1252_1_524 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 804) ec53842_1252_1_314

@[reducible] noncomputable def ec53842_1252_1_525 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3310089766545638466850400064921246918579400) ec53842_1252_1_226

@[reducible] noncomputable def ec53842_1252_1_526 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 217780714829400616626524188132486102384640) ec53842_1252_1_56

@[reducible] noncomputable def ec53842_1252_1_527 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10128528054038388995581923219210440) ec53842_1252_1_92

@[reducible] noncomputable def ec53842_1252_1_528 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 126752383275035493939602143762186440) ec53842_1252_1_186

@[reducible] noncomputable def ec53842_1252_1_529 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20615485181679236) ec53842_1252_1_177

@[reducible] noncomputable def ec53842_1252_1_530 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 52612451669628661686064993776) ec53842_1252_1_27

@[reducible] noncomputable def ec53842_1252_1_531 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8) ec53842_1252_1_120 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) ec53842_1252_1_120) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) ec53842_1252_1_120

@[reducible] noncomputable def ec53842_1252_1_535 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5444517870734991237192767348376622333972) ec53842_1252_1_268

@[reducible] noncomputable def ec53842_1252_1_539 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec53842_1252_1_62 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec53842_1252_1_62) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) ec53842_1252_1_62

@[reducible] noncomputable def ec53842_1252_1_540 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14197686721937199277890067391448208508) ec53842_1252_1_255

@[reducible] noncomputable def ec53842_1252_1_544 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 332124457259796103210141292332005772000) ec53842_1252_1_288

@[reducible] noncomputable def ec53842_1252_1_546 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83888720) ec53842_1252_1_315 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83888720) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83888720) ec53842_1252_1_315) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 83888720) ec53842_1252_1_315

@[reducible] noncomputable def ec53842_1252_1_549 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 549756076036) ec53842_1252_1_217

@[reducible] noncomputable def ec53842_1252_1_552 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5802843934150220033556480052) ec53842_1252_1_8

@[reducible] noncomputable def ec53842_1252_1_553 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4) ec53842_1252_1_132 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4) ec53842_1252_1_132

@[reducible] noncomputable def ec53842_1252_1_554 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2901421967075110019452115606000) ec53842_1252_1_316

@[reducible] noncomputable def ec53842_1252_1_555 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 316907814353778891874657632272) ec53842_1252_1_279 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 316907814353778891874657632272) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 316907814353778891874657632272) ec53842_1252_1_279) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 316907814353778891874657632272) ec53842_1252_1_279

@[reducible] noncomputable def ec53842_1252_1_556 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1208925819614629174771719000800) ec53842_1252_1_119 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1208925819614629174771719000800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1208925819614629174771719000800) ec53842_1252_1_119) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1208925819614629174771719000800) ec53842_1252_1_119

@[reducible] noncomputable def ec53842_1252_1_569 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_463

@[reducible] noncomputable def ec53842_1252_1_574 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_519

@[reducible] noncomputable def ec53842_1252_1_575 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_524

@[reducible] noncomputable def ec53842_1252_1_578 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_389

@[reducible] noncomputable def ec53842_1252_1_615 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_464

@[reducible] noncomputable def ec53842_1252_1_631 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 380295175232765542011110737314156) ec53842_1252_1_494

@[reducible] noncomputable def ec53842_1252_1_632 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1208925819614629174771719000800) ec53842_1252_1_500

@[reducible] noncomputable def ec53842_1252_1_633 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 517201444892498625819050619845012173948) ec53842_1252_1_413

@[reducible] noncomputable def ec53842_1252_1_635 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3236) ec53842_1252_1_392

@[reducible] noncomputable def ec53842_1252_1_638 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_506

@[reducible] noncomputable def ec53842_1252_1_639 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 158456325028528675049646850008) ec53842_1252_1_422 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 158456325028528675049646850008) ec53842_1252_1_422

@[reducible] noncomputable def ec53842_1252_1_640 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 804) ec53842_1252_1_524 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 804) ec53842_1252_1_524

@[reducible] noncomputable def ec53842_1252_1_641 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6247538564456075083043115016763868285252403200) ec53842_1252_1_401

@[reducible] noncomputable def ec53842_1252_1_643 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 872305872233851041640412622529434379904500) ec53842_1252_1_465

@[reducible] noncomputable def ec53842_1252_1_644 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 332124457259796103210141292332006181200) ec53842_1252_1_398

@[reducible] noncomputable def ec53842_1252_1_646 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8) ec53842_1252_1_440 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8) ec53842_1252_1_440

@[reducible] noncomputable def ec53842_1252_1_647 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec53842_1252_1_464

@[reducible] noncomputable def ec53842_1252_1_649 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83888720) ec53842_1252_1_406 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83888720) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83888720) ec53842_1252_1_406) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 83888720) ec53842_1252_1_406

@[reducible] noncomputable def ec53842_1252_1_650 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 120892581961462917480172400) ec53842_1252_1_400 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 120892581961462917480172400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 120892581961462917480172400) ec53842_1252_1_400) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 120892581961462917480172400) ec53842_1252_1_400

@[reducible] noncomputable def ec53842_1252_1_654 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14458752802590964930269699481200) ec53842_1252_1_470 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14458752802590964930269699481200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14458752802590964930269699481200) ec53842_1252_1_470) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14458752802590964930269699481200) ec53842_1252_1_470

@[reducible] noncomputable def ec53842_1252_1_655 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 872305872233851041640412622529441223911200) ec53842_1252_1_508

@[reducible] noncomputable def ec53842_1252_1_656 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10883591223599295816002223550863929053282304) ec53842_1252_1_489

@[reducible] noncomputable def ec53842_1252_1_660 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2535301200335566221169387691409408100) ec53842_1252_1_504 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2535301200335566221169387691409408100) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2535301200335566221169387691409408100) ec53842_1252_1_504) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2535301200335566221169387691409408100) ec53842_1252_1_504

@[reducible] noncomputable def ec53842_1252_1_661 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 332306998941393264965510945419558916) ec53842_1252_1_375

@[reducible] noncomputable def ec53842_1252_1_662 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 190658605344196358897279427811492541235300) ec53842_1252_1_357

@[reducible] noncomputable def ec53842_1252_1_664 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 317544) ec53842_1252_1_399

@[reducible] noncomputable def ec53842_1252_1_666 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10128528054038388995581923219210440) ec53842_1252_1_527

@[reducible] noncomputable def ec53842_1252_1_670 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8388872) ec53842_1252_1_493 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8388872) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8388872) ec53842_1252_1_493) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8388872) ec53842_1252_1_493

@[reducible] noncomputable def ec53842_1252_1_674 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 950737949639244690543631748020317560) ec53842_1252_1_347

@[reducible] noncomputable def ec53842_1252_1_676 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 52612451669628661686064993776) ec53842_1252_1_530

@[reducible] noncomputable def ec53842_1252_1_677 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2901421967075110019452115606000) ec53842_1252_1_554 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2901421967075110019452115606000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2901421967075110019452115606000) ec53842_1252_1_554) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2901421967075110019452115606000) ec53842_1252_1_554

@[reducible] noncomputable def ec53842_1252_1_679 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2140871539058939821703489597506278540679053312) ec53842_1252_1_516

@[reducible] noncomputable def ec53842_1252_1_681 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 316907814353778891874657632272) ec53842_1252_1_395

@[reducible] noncomputable def ec53842_1252_1_684 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec53842_1252_1_519 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec53842_1252_1_519) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) ec53842_1252_1_519

@[reducible] noncomputable def ec53842_1252_1_690 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5444517870734991237192767348376622333972) ec53842_1252_1_535

@[reducible] noncomputable def ec53842_1252_1_693 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22817686625591736935594303684628) ec53842_1252_1_450

@[reducible] noncomputable def ec53842_1252_1_694 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11968365614184828830239969700) ec53842_1252_1_473

@[reducible] noncomputable def ec53842_1252_1_698 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8388872) ec53842_1252_1_493

@[reducible] noncomputable def ec53842_1252_1_701 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 49000660836615138741013749567003868790784) ec53842_1252_1_414

@[reducible] noncomputable def ec53842_1252_1_702 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 332124457259796103210141292332005772000) ec53842_1252_1_544

@[reducible] noncomputable def ec53842_1252_1_707 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2369494606444673182552559486000) ec53842_1252_1_416 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2369494606444673182552559486000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2369494606444673182552559486000) ec53842_1252_1_416) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2369494606444673182552559486000) ec53842_1252_1_416

@[reducible] noncomputable def ec53842_1252_1_708 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12582916) ec53842_1252_1_346

@[reducible] noncomputable def ec53842_1252_1_712 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 142750238123025875016552055780012) ec53842_1252_1_393

@[reducible] noncomputable def ec53842_1252_1_713 :
    Nat :=
  ec53842_1252_1_578 (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_714 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 116307449626109512305959039778160291577876) ec53842_1252_1_418

@[reducible] noncomputable def ec53842_1252_1_715 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83888720) ec53842_1252_1_406

@[reducible] noncomputable def ec53842_1252_1_716 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4456456) ec53842_1252_1_353 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4456456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) ec53842_1252_1_353) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4456456) ec53842_1252_1_353

@[reducible] noncomputable def ec53842_1252_1_717 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 549756076036) ec53842_1252_1_549

@[reducible] noncomputable def ec53842_1252_1_720 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 33849922949209616893608014800) ec53842_1252_1_380

@[reducible] noncomputable def ec53842_1252_1_721 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1208925819614629174771719000800) ec53842_1252_1_500 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1208925819614629174771719000800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1208925819614629174771719000800) ec53842_1252_1_500) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1208925819614629174771719000800) ec53842_1252_1_500

@[reducible] noncomputable def ec53842_1252_1_722 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2535301200335566221169387690360832100) ec53842_1252_1_521

@[reducible] noncomputable def ec53842_1252_1_723 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5802843934150220033556480052) ec53842_1252_1_552

@[reducible] noncomputable def ec53842_1252_1_724 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3486039150627630854304923914368) ec53842_1252_1_351

@[reducible] noncomputable def ec53842_1252_1_725 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14197686721937199277890067391448208508) ec53842_1252_1_540

@[reducible] noncomputable def ec53842_1252_1_726 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2319450368) ec53842_1252_1_417 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2319450368) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2319450368) ec53842_1252_1_417) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2319450368) ec53842_1252_1_417

@[reducible] noncomputable def ec53842_1252_1_727 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83369143549551913809252967399098625141191480000) ec53842_1252_1_367

@[reducible] noncomputable def ec53842_1252_1_728 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 311537811512089657728718793760513196052) ec53842_1252_1_364 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 311537811512089657728718793760513196052) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 311537811512089657728718793760513196052) ec53842_1252_1_364) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 311537811512089657728718793760513196052) ec53842_1252_1_364

@[reducible] noncomputable def ec53842_1252_1_729 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1951035452224365405039452209157621699911154500) ec53842_1252_1_460

@[reducible] noncomputable def ec53842_1252_1_731 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) ec53842_1252_1_468

@[reducible] noncomputable def ec53842_1252_1_732 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4352132950612665029178174806400) ec53842_1252_1_446

@[reducible] noncomputable def ec53842_1252_1_744 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec53842_1252_1_519

@[reducible] noncomputable def ec53842_1252_1_745 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14458752802590964930269699481200) ec53842_1252_1_470

@[reducible] noncomputable def ec53842_1252_1_753 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 168363582464) ec53842_1252_1_444

@[reducible] noncomputable def ec53842_1252_1_754 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32) ec53842_1252_1_356 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32) ec53842_1252_1_356) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 32) ec53842_1252_1_356

@[reducible] noncomputable def ec53842_1252_1_766 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) ec53842_1252_1_387 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) ec53842_1252_1_387) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) ec53842_1252_1_387

@[reducible] noncomputable def ec53842_1252_1_767 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 316912650057057350099293700140) ec53842_1252_1_360

@[reducible] noncomputable def ec53842_1252_1_768 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2901421967075110019452115606000) ec53842_1252_1_554

@[reducible] noncomputable def ec53842_1252_1_769 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) ec53842_1252_1_387

@[reducible] noncomputable def ec53842_1252_1_770 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) ec53842_1252_1_353

@[reducible] noncomputable def ec53842_1252_1_771 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec53842_1252_1_519 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_1252_1_519

@[reducible] noncomputable def ec53842_1252_1_772 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 136) ec53842_1252_1_410

@[reducible] noncomputable def ec53842_1252_1_773 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) ec53842_1252_1_378 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4194308) ec53842_1252_1_378

@[reducible] noncomputable def ec53842_1252_1_778 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1267650598173055508220557280457523300) ec53842_1252_1_462

@[reducible] noncomputable def ec53842_1252_1_779 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2176066475306332514589087402000) ec53842_1252_1_362

@[reducible] noncomputable def ec53842_1252_1_780 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2319450368) ec53842_1252_1_417

@[reducible] noncomputable def ec53842_1252_1_786 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4835703278458516699086852) ec53842_1252_1_404 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4835703278458516699086852) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278458516699086852) ec53842_1252_1_404) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4835703278458516699086852) ec53842_1252_1_404

@[reducible] noncomputable def ec53842_1252_1_788 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 87150978765690771357622953620276300) ec53842_1252_1_442

@[reducible] noncomputable def ec53842_1252_1_791 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) ec53842_1252_1_346 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12582916) ec53842_1252_1_346) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12582916) ec53842_1252_1_346

@[reducible] noncomputable def ec53842_1252_1_792 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 217780714829400616626524188132486102384640) ec53842_1252_1_526

@[reducible] noncomputable def ec53842_1252_1_797 :
    Nat :=
  ec53842_1252_1_615 (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_798 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2535301200335566221169387690465689700) ec53842_1252_1_501

@[reducible] noncomputable def ec53842_1252_1_799 :
    Nat :=
  ec53842_1252_1_569 (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_802 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278458516699086852) ec53842_1252_1_404

@[reducible] noncomputable def ec53842_1252_1_805 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 148) ec53842_1252_1_512

@[reducible] noncomputable def ec53842_1252_1_807 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20615485181679236) ec53842_1252_1_529

@[reducible] noncomputable def ec53842_1252_1_809 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3310089766545638466850400064921246918579400) ec53842_1252_1_525

@[reducible] noncomputable def ec53842_1252_1_810 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2535301200335566221169387691409408100) ec53842_1252_1_504

@[reducible] noncomputable def ec53842_1252_1_813 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3600127704648171500445806374896543088) ec53842_1252_1_374

@[reducible] noncomputable def ec53842_1252_1_814 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4718596) ec53842_1252_1_492

@[reducible] noncomputable def ec53842_1252_1_815 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 126752383275035493939602143762186440) ec53842_1252_1_528

@[reducible] noncomputable def ec53842_1252_1_816 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2374304925357441124) ec53842_1252_1_350

@[reducible] noncomputable def ec53842_1252_1_818 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 316912650057057350099298156548) ec53842_1252_1_443

@[reducible] noncomputable def ec53842_1252_1_819 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26296400) ec53842_1252_1_396

@[reducible] noncomputable def ec53842_1252_1_820 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 549756076036) ec53842_1252_1_549 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 549756076036) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 549756076036) ec53842_1252_1_549) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 549756076036) ec53842_1252_1_549

@[reducible] noncomputable def ec53842_1252_1_823 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32) ec53842_1252_1_356

@[reducible] noncomputable def ec53842_1252_1_824 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 120892581961462917480172400) ec53842_1252_1_400

@[reducible] noncomputable def ec53842_1252_1_827 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 169249614746048084468043740) ec53842_1252_1_424

@[reducible] noncomputable def ec53842_1252_1_828 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5270916573519783202004673083600) ec53842_1252_1_480

@[reducible] noncomputable def ec53842_1252_1_829 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40) ec53842_1252_1_409

@[reducible] noncomputable def ec53842_1252_1_833 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4792181948952390048795074340884) ec53842_1252_1_385

@[reducible] noncomputable def ec53842_1252_1_834 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2369494606444673182552559486000) ec53842_1252_1_416

@[reducible] noncomputable def ec53842_1252_1_835 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20763508359450288047528906652204634295600) ec53842_1252_1_459

@[reducible] noncomputable def ec53842_1252_1_838 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 653336699970331114869681998042718005170274304) ec53842_1252_1_495

@[reducible] noncomputable def ec53842_1252_1_841 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) ec53842_1252_1_464 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec53842_1252_1_464) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) ec53842_1252_1_464

@[reducible] noncomputable def ec53842_1252_1_844 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13611192907819111256651340604668876161527200) ec53842_1252_1_488

@[reducible] noncomputable def ec53842_1252_1_846 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 311537811512089657728718793760513196052) ec53842_1252_1_364

@[reducible] noncomputable def ec53842_1252_1_847 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1426102089553479618244409426084) ec53842_1252_1_469

@[reducible] noncomputable def ec53842_1252_1_848 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 435213295061266502917818636) ec53842_1252_1_358

@[reducible] noncomputable def ec53842_1252_1_852 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) ec53842_1252_1_468 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) ec53842_1252_1_468) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24) ec53842_1252_1_468

@[reducible] noncomputable def ec53842_1252_1_871 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_816

@[reducible] noncomputable def ec53842_1252_1_918 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_723

@[reducible] noncomputable def ec53842_1252_1_926 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_753

@[reducible] noncomputable def ec53842_1252_1_978 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_802

@[reducible] noncomputable def ec53842_1252_1_990 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_664

@[reducible] noncomputable def ec53842_1252_1_995 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_717

@[reducible] noncomputable def ec53842_1252_1_1000 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_818

@[reducible] noncomputable def ec53842_1252_1_1001 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_767

@[reducible] noncomputable def ec53842_1252_1_1003 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83888720) ec53842_1252_1_715 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83888720) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83888720) ec53842_1252_1_715) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 83888720) ec53842_1252_1_715

@[reducible] noncomputable def ec53842_1252_1_1004 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 872305872233851041640412622529441223911200) ec53842_1252_1_655

@[reducible] noncomputable def ec53842_1252_1_1005 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83369143549551913809252967399098625141191480000) ec53842_1252_1_727

@[reducible] noncomputable def ec53842_1252_1_1007 :
    Nat :=
  ec53842_1252_1_926 (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_1008 :
    Nat :=
  ec53842_1252_1_1000 (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_1009 :
    Nat :=
  ec53842_1252_1_871 (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_1011 :
    Nat :=
  ec53842_1252_1_575 ec53842_1252_1_314

@[reducible] noncomputable def ec53842_1252_1_1012 :
    Nat :=
  Nat.add (nat_lit 0) ec53842_1252_1_713

@[reducible] noncomputable def ec53842_1252_1_1013 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22817686625591736935594303684628) ec53842_1252_1_693

@[reducible] noncomputable def ec53842_1252_1_1014 :
    Nat :=
  ec53842_1252_1_978 (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_1015 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3310089766545638466850400064921246918579400) ec53842_1252_1_809

@[reducible] noncomputable def ec53842_1252_1_1016 :
    Nat :=
  Nat.mul (nat_lit 47536897508558602514894678687744) ec53842_1252_1_799

@[reducible] noncomputable def ec53842_1252_1_1017 :
    Nat :=
  ec53842_1252_1_990 (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_1018 :
    Nat :=
  ec53842_1252_1_574 ec53842_1252_1_62

@[reducible] noncomputable def ec53842_1252_1_1019 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5444517870734991237192767348376622333972) ec53842_1252_1_690

@[reducible] noncomputable def ec53842_1252_1_1020 :
    Nat :=
  ec53842_1252_1_918 (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_1021 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 126752383275035493939602143762186440) ec53842_1252_1_815

@[reducible] noncomputable def ec53842_1252_1_1022 :
    Nat :=
  Nat.mul (nat_lit 3) ec53842_1252_1_797

@[reducible] noncomputable def ec53842_1252_1_1023 :
    Nat :=
  ec53842_1252_1_995 (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_1026 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4456456) ec53842_1252_1_770 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4456456) ec53842_1252_1_770

@[reducible] noncomputable def ec53842_1252_1_1033 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) ec53842_1252_1_731

@[reducible] noncomputable def ec53842_1252_1_1035 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  fun (C : Nat) ↦ ec53842_1252_1_225 (ec53842_1252_1_338 C) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

@[reducible] noncomputable def ec53842_1252_1_1036 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 33849922949209616893608014800) ec53842_1252_1_720

@[reducible] noncomputable def ec53842_1252_1_1039 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4792181948952390048795074340884) ec53842_1252_1_833

@[reducible] noncomputable def ec53842_1252_1_1045 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_638

@[reducible] noncomputable def ec53842_1252_1_1046 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 49000660836615138741013749567003868790784) ec53842_1252_1_701

@[reducible] noncomputable def ec53842_1252_1_1047 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40) ec53842_1252_1_829

@[reducible] noncomputable def ec53842_1252_1_1055 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 316907814353778891874657632272) ec53842_1252_1_681

@[reducible] noncomputable def ec53842_1252_1_1058 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 332306998941393264965510945419558916) ec53842_1252_1_661

@[reducible] noncomputable def ec53842_1252_1_1059 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2140871539058939821703489597506278540679053312) ec53842_1252_1_679

@[reducible] noncomputable def ec53842_1252_1_1062 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1426102089553479618244409426084) ec53842_1252_1_847

@[reducible] noncomputable def ec53842_1252_1_1065 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10128528054038388995581923219210440) ec53842_1252_1_666

@[reducible] noncomputable def ec53842_1252_1_1066 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8388872) ec53842_1252_1_698

@[reducible] noncomputable def ec53842_1252_1_1068 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14197686721937199277890067391448208508) ec53842_1252_1_725

@[reducible] noncomputable def ec53842_1252_1_1073 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 190658605344196358897279427811492541235300) ec53842_1252_1_662

@[reducible] noncomputable def ec53842_1252_1_1075 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 872305872233851041640412622529434379904500) ec53842_1252_1_643

@[reducible] noncomputable def ec53842_1252_1_1077 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1208925819614629174771719000800) ec53842_1252_1_632

@[reducible] noncomputable def ec53842_1252_1_1078 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4718596) ec53842_1252_1_814 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4718596) ec53842_1252_1_814

@[reducible] noncomputable def ec53842_1252_1_1085 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2901421967075110019452115606000) ec53842_1252_1_768

@[reducible] noncomputable def ec53842_1252_1_1087 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14458752802590964930269699481200) ec53842_1252_1_745

@[reducible] noncomputable def ec53842_1252_1_1088 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1208925819614629174771719000800) ec53842_1252_1_632 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1208925819614629174771719000800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1208925819614629174771719000800) ec53842_1252_1_632) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1208925819614629174771719000800) ec53842_1252_1_632

@[reducible] noncomputable def ec53842_1252_1_1091 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 311537811512089657728718793760513196052) ec53842_1252_1_846

@[reducible] noncomputable def ec53842_1252_1_1092 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 549756076036) ec53842_1252_1_717 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 549756076036) ec53842_1252_1_717

@[reducible] noncomputable def ec53842_1252_1_1095 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2176066475306332514589087402000) ec53842_1252_1_779

@[reducible] noncomputable def ec53842_1252_1_1103 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1267650598173055508220557280457523300) ec53842_1252_1_778

@[reducible] noncomputable def ec53842_1252_1_1108 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 311537811512089657728718793760513196052) ec53842_1252_1_846 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 311537811512089657728718793760513196052) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 311537811512089657728718793760513196052) ec53842_1252_1_846) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 311537811512089657728718793760513196052) ec53842_1252_1_846

@[reducible] noncomputable def ec53842_1252_1_1110 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11968365614184828830239969700) ec53842_1252_1_694

@[reducible] noncomputable def ec53842_1252_1_1115 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1951035452224365405039452209157621699911154500) ec53842_1252_1_729

@[reducible] noncomputable def ec53842_1252_1_1118 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) ec53842_1252_1_731 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) ec53842_1252_1_731) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24) ec53842_1252_1_731

@[reducible] noncomputable def ec53842_1252_1_1121 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4352132950612665029178174806400) ec53842_1252_1_732

@[reducible] noncomputable def ec53842_1252_1_1123 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83888720) ec53842_1252_1_715

@[reducible] noncomputable def ec53842_1252_1_1125 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2535301200335566221169387691409408100) ec53842_1252_1_810

@[reducible] noncomputable def ec53842_1252_1_1126 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 332124457259796103210141292332005772000) ec53842_1252_1_702

@[reducible] noncomputable def ec53842_1252_1_1130 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 52612451669628661686064993776) ec53842_1252_1_676

@[reducible] noncomputable def ec53842_1252_1_1135 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 217780714829400616626524188132486102384640) ec53842_1252_1_792

@[reducible] noncomputable def ec53842_1252_1_1143 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) ec53842_1252_1_647 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec53842_1252_1_647) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) ec53842_1252_1_647

@[reducible] noncomputable def ec53842_1252_1_1145 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13611192907819111256651340604668876161527200) ec53842_1252_1_844

@[reducible] noncomputable def ec53842_1252_1_1152 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) ec53842_1252_1_708 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12582916) ec53842_1252_1_708

@[reducible] noncomputable def ec53842_1252_1_1156 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 332124457259796103210141292332006181200) ec53842_1252_1_644

@[reducible] noncomputable def ec53842_1252_1_1160 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 120892581961462917480172400) ec53842_1252_1_824

@[reducible] noncomputable def ec53842_1252_1_1167 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 87150978765690771357622953620276300) ec53842_1252_1_788

@[reducible] noncomputable def ec53842_1252_1_1169 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 316907814353778891874657632272) ec53842_1252_1_681 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 316907814353778891874657632272) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 316907814353778891874657632272) ec53842_1252_1_681) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 316907814353778891874657632272) ec53842_1252_1_681

@[reducible] noncomputable def ec53842_1252_1_1174 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4835703278458516699086852) ec53842_1252_1_802 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4835703278458516699086852) ec53842_1252_1_802

@[reducible] noncomputable def ec53842_1252_1_1181 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec53842_1252_1_647

@[reducible] noncomputable def ec53842_1252_1_1190 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 653336699970331114869681998042718005170274304) ec53842_1252_1_838

@[reducible] noncomputable def ec53842_1252_1_1195 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec53842_1252_1_744 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_1252_1_744

@[reducible] noncomputable def ec53842_1252_1_1197 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 435213295061266502917818636) ec53842_1252_1_848

@[reducible] noncomputable def ec53842_1252_1_1203 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 11968365614184828830239969700) ec53842_1252_1_694 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 11968365614184828830239969700) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11968365614184828830239969700) ec53842_1252_1_694) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 11968365614184828830239969700) ec53842_1252_1_694

@[reducible] noncomputable def ec53842_1252_1_1207 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6247538564456075083043115016763868285252403200) ec53842_1252_1_641

@[reducible] noncomputable def ec53842_1252_1_1210 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 142750238123025875016552055780012) ec53842_1252_1_712

@[reducible] noncomputable def ec53842_1252_1_1211 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4) (nat_lit 1)) :=
  fun (C : Nat) ↦ ec53842_1252_1_293 (ec53842_1252_1_338 C) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4))

@[reducible] noncomputable def ec53842_1252_1_1213 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20615485181679236) ec53842_1252_1_807

@[reducible] noncomputable def ec53842_1252_1_1215 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14458752802590964930269699481200) ec53842_1252_1_745 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14458752802590964930269699481200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14458752802590964930269699481200) ec53842_1252_1_745) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14458752802590964930269699481200) ec53842_1252_1_745

@[reducible] noncomputable def ec53842_1252_1_1217 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec53842_1252_1_62 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec53842_1252_1_62) :=
  fun (C : Nat) ↦ ec53842_1252_1_539 (ec53842_1252_1_338 C)

@[reducible] noncomputable def ec53842_1252_1_1221 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) ec53842_1252_1_769

@[reducible] noncomputable def ec53842_1252_1_1227 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 950737949639244690543631748020317560) ec53842_1252_1_674

@[reducible] noncomputable def ec53842_1252_1_1228 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2535301200335566221169387690360832100) ec53842_1252_1_722

@[reducible] noncomputable def ec53842_1252_1_1233 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3486039150627630854304923914368) ec53842_1252_1_724

@[reducible] noncomputable def ec53842_1252_1_1237 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 116307449626109512305959039778160291577876) ec53842_1252_1_714

@[reducible] noncomputable def ec53842_1252_1_1244 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8388872) ec53842_1252_1_698 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8388872) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8388872) ec53842_1252_1_698) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8388872) ec53842_1252_1_698

@[reducible] noncomputable def ec53842_1252_1_1252 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32) ec53842_1252_1_823 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32) ec53842_1252_1_823) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 32) ec53842_1252_1_823

@[reducible] noncomputable def ec53842_1252_1_1254 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 517201444892498625819050619845012173948) ec53842_1252_1_633

@[reducible] noncomputable def ec53842_1252_1_1255 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20763508359450288047528906652204634295600) ec53842_1252_1_835

@[reducible] noncomputable def ec53842_1252_1_1264 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 169249614746048084468043740) ec53842_1252_1_827

@[reducible] noncomputable def ec53842_1252_1_1265 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2319450368) ec53842_1252_1_780 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2319450368) ec53842_1252_1_780

@[reducible] noncomputable def ec53842_1252_1_1271 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 380295175232765542011110737314156) ec53842_1252_1_631

@[reducible] noncomputable def ec53842_1252_1_1277 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4) (nat_lit 1)) :=
  fun (c : Nat) ↦ ec53842_1252_1_293 (ec53842_1252_1_344 c) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4))

@[reducible] noncomputable def ec53842_1252_1_1278 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5270916573519783202004673083600) ec53842_1252_1_828

@[reducible] noncomputable def ec53842_1252_1_1279 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10883591223599295816002223550863929053282304) ec53842_1252_1_656

@[reducible] noncomputable def ec53842_1252_1_1285 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) ec53842_1252_1_647 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec53842_1252_1_647

@[reducible] noncomputable def ec53842_1252_1_1287 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2535301200335566221169387690465689700) ec53842_1252_1_798

@[reducible] noncomputable def ec53842_1252_1_1295 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3600127704648171500445806374896543088) ec53842_1252_1_813

@[reducible] noncomputable def ec53842_1252_1_1296 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2369494606444673182552559486000) ec53842_1252_1_834

@[reducible] noncomputable def ec53842_1252_1_1299 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) ec53842_1252_1_769 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) ec53842_1252_1_769) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) ec53842_1252_1_769

@[reducible] noncomputable def ec53842_1252_1_1300 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 136) ec53842_1252_1_772

@[reducible] noncomputable def ec53842_1252_1_1306 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2901421967075110019452115606000) ec53842_1252_1_768 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2901421967075110019452115606000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2901421967075110019452115606000) ec53842_1252_1_768) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2901421967075110019452115606000) ec53842_1252_1_768

@[reducible] noncomputable def ec53842_1252_1_1360 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) :=
  ec53842_1252_1_136 ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8))

@[reducible] noncomputable def ec53842_1252_1_1364 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 380295175232765542011110737314156) ec53842_1252_1_1271

@[reducible] noncomputable def ec53842_1252_1_1365 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 142750238123025875016552055780012) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 142750238123025875016552055780012) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 142750238123025875016552055780012) (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 142750238123025875016552055780012))

@[reducible] noncomputable def ec53842_1252_1_1368 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1080891692628018462732) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1080891692628018462732) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1080891692628018462732) (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1080891692628018462732))

@[reducible] noncomputable def ec53842_1252_1_1371 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12582916) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12582916) (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12582916))

@[reducible] noncomputable def ec53842_1252_1_1372 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10883591223599295816002223550863929053282304) ec53842_1252_1_1279

@[reducible] noncomputable def ec53842_1252_1_1373 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 70837317968069817968623628) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 70837317968069817968623628) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 70837317968069817968623628) (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 70837317968069817968623628))

@[reducible] noncomputable def ec53842_1252_1_1374 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13611192907819111256651340604668876161527200) ec53842_1252_1_1145

@[reducible] noncomputable def ec53842_1252_1_1375 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1208925819614629174771719000800) ec53842_1252_1_1077

@[reducible] noncomputable def ec53842_1252_1_1376 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 190658605344196358897279427811492541235300) ec53842_1252_1_1073

@[reducible] noncomputable def ec53842_1252_1_1377 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 120892581961462917480172400) ec53842_1252_1_1160

@[reducible] noncomputable def ec53842_1252_1_1379 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1951035452224365405039452209157621699911154500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1951035452224365405039452209157621699911154500) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1951035452224365405039452209157621699911154500) (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1951035452224365405039452209157621699911154500))

@[reducible] noncomputable def ec53842_1252_1_1380 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 71229147757380897720100) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 71229147757380897720100) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 71229147757380897720100) (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 71229147757380897720100))

@[reducible] noncomputable def ec53842_1252_1_1381 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1006633444) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1006633444) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1006633444) (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1006633444))

@[reducible] noncomputable def ec53842_1252_1_1383 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 872305872233851041640412622529434379904500) ec53842_1252_1_1075

@[reducible] noncomputable def ec53842_1252_1_1384 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 11805826135181582804451328) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11805826135181582804451328) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 11805826135181582804451328) (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 11805826135181582804451328))

@[reducible] noncomputable def ec53842_1252_1_1387 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 872305872233851041640412622529441223911200) ec53842_1252_1_1004

@[reducible] noncomputable def ec53842_1252_1_1389 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 65970698190848) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 65970698190848) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 65970698190848) (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 65970698190848))

@[reducible] noncomputable def ec53842_1252_1_1390 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1076))

@[reducible] noncomputable def ec53842_1252_1_1392 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20))

@[reducible] noncomputable def ec53842_1252_1_1394 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83888720) ec53842_1252_1_315 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83888720) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83888720) ec53842_1252_1_315) :=
  ec53842_1252_1_546 ec53842_1252_1_576

@[reducible] noncomputable def ec53842_1252_1_1396 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2901421967075110019452115606000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2901421967075110019452115606000) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2901421967075110019452115606000) (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2901421967075110019452115606000))

@[reducible] noncomputable def ec53842_1252_1_1397 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2535301200335566221169387691409408100) ec53842_1252_1_1125 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2535301200335566221169387691409408100) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2535301200335566221169387691409408100) ec53842_1252_1_1125) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2535301200335566221169387691409408100) ec53842_1252_1_1125

@[reducible] noncomputable def ec53842_1252_1_1406 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2535301200335566221169387691409408100) ec53842_1252_1_1125

@[reducible] noncomputable def ec53842_1252_1_1407 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2369494606444673182552559486000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2369494606444673182552559486000) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2369494606444673182552559486000) (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2369494606444673182552559486000))

@[reducible] noncomputable def ec53842_1252_1_1409 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 158456325028528675049646850108) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 158456325028528675049646850108) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 158456325028528675049646850108) (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 158456325028528675049646850108))

@[reducible] noncomputable def ec53842_1252_1_1410 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 21778071482940056827133360095977692463108) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21778071482940056827133360095977692463108) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 21778071482940056827133360095977692463108) (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 21778071482940056827133360095977692463108))

@[reducible] noncomputable def ec53842_1252_1_1411 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1267650598173055508220557280457523300) ec53842_1252_1_1103

@[reducible] noncomputable def ec53842_1252_1_1412 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 217780714829400616626524188132486102384640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 217780714829400616626524188132486102384640) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 217780714829400616626524188132486102384640) (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 217780714829400616626524188132486102384640))

@[reducible] noncomputable def ec53842_1252_1_1413 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3912) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3912) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3912) (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3912))

@[reducible] noncomputable def ec53842_1252_1_1415 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4835703278458516699086852) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278458516699086852) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4835703278458516699086852) (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4835703278458516699086852))

@[reducible] noncomputable def ec53842_1252_1_1417 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20615485181679236) ec53842_1252_1_1213

@[reducible] noncomputable def ec53842_1252_1_1425 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3310089766545638466850400064921246918579400) ec53842_1252_1_1015

@[reducible] noncomputable def ec53842_1252_1_1427 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 311537811512089657728718793760513196052) ec53842_1252_1_1091 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 311537811512089657728718793760513196052) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 311537811512089657728718793760513196052) ec53842_1252_1_1091) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 311537811512089657728718793760513196052) ec53842_1252_1_1091

@[reducible] noncomputable def ec53842_1252_1_1428 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 517201444892498625819050619845012173948) ec53842_1252_1_1254

@[reducible] noncomputable def ec53842_1252_1_1430 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4642394470355423590391717560324) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4642394470355423590391717560324) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4642394470355423590391717560324) (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4642394470355423590391717560324))

@[reducible] noncomputable def ec53842_1252_1_1431 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 217780714829400616626524188132486102384640) ec53842_1252_1_1135

@[reducible] noncomputable def ec53842_1252_1_1434 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2748758097940004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2748758097940004) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2748758097940004) (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2748758097940004))

@[reducible] noncomputable def ec53842_1252_1_1435 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 116307449626109512305959039778160291577876) ec53842_1252_1_1237

@[reducible] noncomputable def ec53842_1252_1_1438 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 33849922949209616893608014800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 33849922949209616893608014800) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 33849922949209616893608014800) (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 33849922949209616893608014800))

@[reducible] noncomputable def ec53842_1252_1_1440 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 49000660836615138741013749567003868790784) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 49000660836615138741013749567003868790784) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 49000660836615138741013749567003868790784) (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 49000660836615138741013749567003868790784))

@[reducible] noncomputable def ec53842_1252_1_1442 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1208925819614629174771724000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1208925819614629174771724000) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1208925819614629174771724000) (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1208925819614629174771724000))

@[reducible] noncomputable def ec53842_1252_1_1443 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 169249614746048084468043740) ec53842_1252_1_1264

@[reducible] noncomputable def ec53842_1252_1_1448 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36229129437284) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36229129437284) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 36229129437284) (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 36229129437284))

@[reducible] noncomputable def ec53842_1252_1_1449 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 190147590034234410059578714750996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 190147590034234410059578714750996) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 190147590034234410059578714750996) (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 190147590034234410059578714750996))

@[reducible] noncomputable def ec53842_1252_1_1451 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 26596368031521841844977711600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26596368031521841844977711600) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 26596368031521841844977711600) (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 26596368031521841844977711600))

@[reducible] noncomputable def ec53842_1252_1_1455 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83369143549551913809252967399098625141191480000) ec53842_1252_1_1005

@[reducible] noncomputable def ec53842_1252_1_1457 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5270916573519783202004673083600) ec53842_1252_1_1278

@[reducible] noncomputable def ec53842_1252_1_1458 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2374304925357441124) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2374304925357441124) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2374304925357441124) (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2374304925357441124))

@[reducible] noncomputable def ec53842_1252_1_1462 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 311537811512089657728718793760513196052) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 311537811512089657728718793760513196052) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 311537811512089657728718793760513196052) (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 311537811512089657728718793760513196052))

@[reducible] noncomputable def ec53842_1252_1_1463 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 34860391506276308510922768384786472) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 34860391506276308510922768384786472) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 34860391506276308510922768384786472) (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 34860391506276308510922768384786472))

@[reducible] noncomputable def ec53842_1252_1_1464 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3486039150627630854304923914368) ec53842_1252_1_1233

@[reducible] noncomputable def ec53842_1252_1_1466 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20763508359450288047528906652204634295600) ec53842_1252_1_1255

@[reducible] noncomputable def ec53842_1252_1_1467 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 316907814353778891874657632272) ec53842_1252_1_1055

@[reducible] noncomputable def ec53842_1252_1_1468 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 332124457259796103210141292332006181200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 332124457259796103210141292332006181200) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 332124457259796103210141292332006181200) (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 332124457259796103210141292332006181200))

@[reducible] noncomputable def ec53842_1252_1_1469 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3600127704648171500445806374896543088) ec53842_1252_1_1295

@[reducible] noncomputable def ec53842_1252_1_1473 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3486039150627630854304923914368) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3486039150627630854304923914368) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3486039150627630854304923914368) (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3486039150627630854304923914368))

@[reducible] noncomputable def ec53842_1252_1_1476 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 316912650057057350099298156548) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 316912650057057350099298156548) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 316912650057057350099298156548) (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 316912650057057350099298156548))

@[reducible] noncomputable def ec53842_1252_1_1478 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) ec53842_1252_1_1033 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) ec53842_1252_1_1033) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24) ec53842_1252_1_1033

@[reducible] noncomputable def ec53842_1252_1_1479 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8388872) ec53842_1252_1_1066 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8388872) ec53842_1252_1_1066

@[reducible] noncomputable def ec53842_1252_1_1480 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 144587528025909649302696994808) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 144587528025909649302696994808) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 144587528025909649302696994808) (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 144587528025909649302696994808))

@[reducible] noncomputable def ec53842_1252_1_1483 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3486039150627630854305293009280) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3486039150627630854305293009280) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3486039150627630854305293009280) (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3486039150627630854305293009280))

@[reducible] noncomputable def ec53842_1252_1_1487 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 316907814353778891874657632272) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 316907814353778891874657632272) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 316907814353778891874657632272) (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 316907814353778891874657632272))

@[reducible] noncomputable def ec53842_1252_1_1492 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36028522141319172) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36028522141319172) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 36028522141319172) (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 36028522141319172))

@[reducible] noncomputable def ec53842_1252_1_1494 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 186722937097108572650602508) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 186722937097108572650602508) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 186722937097108572650602508) (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 186722937097108572650602508))

@[reducible] noncomputable def ec53842_1252_1_1498 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3600127704648171500445806374896543088) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3600127704648171500445806374896543088) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3600127704648171500445806374896543088) (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3600127704648171500445806374896543088))

@[reducible] noncomputable def ec53842_1252_1_1501 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 168363582464) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 168363582464) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 168363582464) (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 168363582464))

@[reducible] noncomputable def ec53842_1252_1_1502 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5776) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5776) (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5776))

@[reducible] noncomputable def ec53842_1252_1_1503 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83369143549551913809252967399098625141191480000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83369143549551913809252967399098625141191480000) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 83369143549551913809252967399098625141191480000) (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 83369143549551913809252967399098625141191480000))

@[reducible] noncomputable def ec53842_1252_1_1504 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6247538564456075083043115016763868285252403200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6247538564456075083043115016763868285252403200) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6247538564456075083043115016763868285252403200) (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 6247538564456075083043115016763868285252403200))

@[reducible] noncomputable def ec53842_1252_1_1506 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1208925819614629174771719000800) ec53842_1252_1_1077 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1208925819614629174771719000800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1208925819614629174771719000800) ec53842_1252_1_1077) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1208925819614629174771719000800) ec53842_1252_1_1077

@[reducible] noncomputable def ec53842_1252_1_1514 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 148) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 148) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 148) (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 148))

@[reducible] noncomputable def ec53842_1252_1_1515 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2176066475306332514589087402000) ec53842_1252_1_1095

@[reducible] noncomputable def ec53842_1252_1_1516 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4835703278458516699086877600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278458516699086877600) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4835703278458516699086877600) (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4835703278458516699086877600))

@[reducible] noncomputable def ec53842_1252_1_1517 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1773580496000225252146077836982722630556514133200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1773580496000225252146077836982722630556514133200) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1773580496000225252146077836982722630556514133200) (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1773580496000225252146077836982722630556514133200))

@[reducible] noncomputable def ec53842_1252_1_1519 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 653336699970331114869681998042718005170274304) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 653336699970331114869681998042718005170274304) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 653336699970331114869681998042718005170274304) (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 653336699970331114869681998042718005170274304))

@[reducible] noncomputable def ec53842_1252_1_1520 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 380295180068468820119157474066472) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 380295180068468820119157474066472) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 380295180068468820119157474066472) (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 380295180068468820119157474066472))

@[reducible] noncomputable def ec53842_1252_1_1526 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4642394470355423590391713103872) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4642394470355423590391713103872) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4642394470355423590391713103872) (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4642394470355423590391713103872))

@[reducible] noncomputable def ec53842_1252_1_1528 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 22817686625591736935594303684628) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22817686625591736935594303684628) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 22817686625591736935594303684628) (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 22817686625591736935594303684628))

@[reducible] noncomputable def ec53842_1252_1_1531 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) (nat_lit 1)) :=
  ec53842_1252_1_141 ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 24))

@[reducible] noncomputable def ec53842_1252_1_1532 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4642394470355423590391713103880) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4642394470355423590391713103880) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4642394470355423590391713103880) (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4642394470355423590391713103880))

@[reducible] noncomputable def ec53842_1252_1_1534 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 435213295061266502917818636) ec53842_1252_1_1197

@[reducible] noncomputable def ec53842_1252_1_1535 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1426102089553479618244409426084) ec53842_1252_1_1062

@[reducible] noncomputable def ec53842_1252_1_1538 :
    (ι : Type) → Fintype ι → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec53842_1252_1_62 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec53842_1252_1_62) :=
  fun (ι : Type) (ec_h0 : Fintype ι) ↦ ec53842_1252_1_539 (ec53842_1252_1_558 ι ec_h0)

@[reducible] noncomputable def ec53842_1252_1_1540 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 653336699970331114869681998042718005170274304) ec53842_1252_1_1190

@[reducible] noncomputable def ec53842_1252_1_1541 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4792181948952390048795074340884) ec53842_1252_1_1039

@[reducible] noncomputable def ec53842_1252_1_1542 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3236) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3236) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3236) (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3236))

@[reducible] noncomputable def ec53842_1252_1_1544 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 136) ec53842_1252_1_1300

@[reducible] noncomputable def ec53842_1252_1_1547 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8388872) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8388872) (nat_lit 1)) :=
  ec53842_1252_1_122 ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8388872))

@[reducible] noncomputable def ec53842_1252_1_1549 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1426102089553479618244409426084) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1426102089553479618244409426084) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1426102089553479618244409426084) (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1426102089553479618244409426084))

@[reducible] noncomputable def ec53842_1252_1_1552 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2374304925246030024) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2374304925246030024) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2374304925246030024) (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2374304925246030024))

@[reducible] noncomputable def ec53842_1252_1_1555 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (nat_lit 1)) :=
  ec53842_1252_1_89 ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16))

@[reducible] noncomputable def ec53842_1252_1_1562 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 19342813113834066796347696) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19342813113834066796347696) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 19342813113834066796347696) (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 19342813113834066796347696))

@[reducible] noncomputable def ec53842_1252_1_1566 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 186722937097108572655058948) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 186722937097108572655058948) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 186722937097108572655058948) (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 186722937097108572655058948))

@[reducible] noncomputable def ec53842_1252_1_1567 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24474148811192214834459761967112) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24474148811192214834459761967112) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24474148811192214834459761967112) (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 24474148811192214834459761967112))

@[reducible] noncomputable def ec53842_1252_1_1570 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20615485181679236) ec53842_1252_1_1213 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20615485181679236) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20615485181679236) ec53842_1252_1_1213) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20615485181679236) ec53842_1252_1_1213

@[reducible] noncomputable def ec53842_1252_1_1571 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4718596) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4718596) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4718596) (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4718596))

@[reducible] noncomputable def ec53842_1252_1_1574 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 52612451669628661686064993776) ec53842_1252_1_1130

@[reducible] noncomputable def ec53842_1252_1_1577 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 517201444892498625819050619845012173948) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 517201444892498625819050619845012173948) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 517201444892498625819050619845012173948) (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 517201444892498625819050619845012173948))

@[reducible] noncomputable def ec53842_1252_1_1579 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4835703278458516694630412) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278458516694630412) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4835703278458516694630412) (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4835703278458516694630412))

@[reducible] noncomputable def ec53842_1252_1_1583 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2901421967075110019452115606000) ec53842_1252_1_1085

@[reducible] noncomputable def ec53842_1252_1_1589 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4456456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4456456) (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4456456))

@[reducible] noncomputable def ec53842_1252_1_1591 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14458752802590964930269699481200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14458752802590964930269699481200) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14458752802590964930269699481200) (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 14458752802590964930269699481200))

@[reducible] noncomputable def ec53842_1252_1_1594 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2176066475306332514589087402000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2176066475306332514589087402000) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2176066475306332514589087402000) (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2176066475306332514589087402000))

@[reducible] noncomputable def ec53842_1252_1_1597 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 116307449626109512305959039778160291577876) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 116307449626109512305959039778160291577876) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 116307449626109512305959039778160291577876) (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 116307449626109512305959039778160291577876))

@[reducible] noncomputable def ec53842_1252_1_1598 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40) (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40))

@[reducible] noncomputable def ec53842_1252_1_1600 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 87150978765690771357622953620276300) ec53842_1252_1_1167

@[reducible] noncomputable def ec53842_1252_1_1601 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 317544) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 317544) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 317544) (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 317544))

@[reducible] noncomputable def ec53842_1252_1_1603 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14197686721937199277890067391448208508) ec53842_1252_1_1068

@[reducible] noncomputable def ec53842_1252_1_1604 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 11968365614184828830239969700) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11968365614184828830239969700) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 11968365614184828830239969700) (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 11968365614184828830239969700))

@[reducible] noncomputable def ec53842_1252_1_1606 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 311537811512089657728718793760513196052) ec53842_1252_1_1091

@[reducible] noncomputable def ec53842_1252_1_1607 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40) ec53842_1252_1_1047

@[reducible] noncomputable def ec53842_1252_1_1608 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2535301200335566221169387690360832100) ec53842_1252_1_1228

@[reducible] noncomputable def ec53842_1252_1_1611 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1267650598173055508220557280457523300) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1267650598173055508220557280457523300) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1267650598173055508220557280457523300) (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1267650598173055508220557280457523300))

@[reducible] noncomputable def ec53842_1252_1_1612 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17430195753138154255461384170110996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17430195753138154255461384170110996) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17430195753138154255461384170110996) (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 17430195753138154255461384170110996))

@[reducible] noncomputable def ec53842_1252_1_1613 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6247538564456075083043115016763868285252403200) ec53842_1252_1_1207

@[reducible] noncomputable def ec53842_1252_1_1614 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 11968365614184828830239969700) ec53842_1252_1_1110 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 11968365614184828830239969700) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11968365614184828830239969700) ec53842_1252_1_1110) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 11968365614184828830239969700) ec53842_1252_1_1110

@[reducible] noncomputable def ec53842_1252_1_1617 :
    (ι : Type) → Fintype ι → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4) (nat_lit 1)) :=
  fun (ι : Type) (ec_h0 : Fintype ι) ↦ ec53842_1252_1_293 (ec53842_1252_1_558 ι ec_h0) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4))

@[reducible] noncomputable def ec53842_1252_1_1618 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 332306998941393264965510945419558916) ec53842_1252_1_1058

@[reducible] noncomputable def ec53842_1252_1_1619 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83888720) ec53842_1252_1_1123 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 83888720) ec53842_1252_1_1123

@[reducible] noncomputable def ec53842_1252_1_1623 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 531927360630436836409344000052) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 531927360630436836409344000052) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 531927360630436836409344000052) (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 531927360630436836409344000052))

@[reducible] noncomputable def ec53842_1252_1_1624 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14458752802590964930269699481200) ec53842_1252_1_1087

@[reducible] noncomputable def ec53842_1252_1_1625 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4980740) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4980740) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4980740) (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4980740))

@[reducible] noncomputable def ec53842_1252_1_1627 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 158456325028528675049646850048) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 158456325028528675049646850048) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 158456325028528675049646850048) (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 158456325028528675049646850048))

@[reducible] noncomputable def ec53842_1252_1_1628 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 120892581961462917480172400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 120892581961462917480172400) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 120892581961462917480172400) (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 120892581961462917480172400))

@[reducible] noncomputable def ec53842_1252_1_1631 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11968365614184828830239969700) ec53842_1252_1_1110

@[reducible] noncomputable def ec53842_1252_1_1632 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2176066475306332514589087402400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2176066475306332514589087402400) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2176066475306332514589087402400) (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2176066475306332514589087402400))

@[reducible] noncomputable def ec53842_1252_1_1633 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83888720) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83888720) (nat_lit 1)) :=
  ec53842_1252_1_97 ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 83888720))

@[reducible] noncomputable def ec53842_1252_1_1637 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 126752383275035493939602143762186440) ec53842_1252_1_1021

@[reducible] noncomputable def ec53842_1252_1_1640 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 380295175232765542011110737314156) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 380295175232765542011110737314156) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 380295175232765542011110737314156) (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 380295175232765542011110737314156))

@[reducible] noncomputable def ec53842_1252_1_1641 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 120892581961462917480172400) ec53842_1252_1_1160 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 120892581961462917480172400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 120892581961462917480172400) ec53842_1252_1_1160) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 120892581961462917480172400) ec53842_1252_1_1160

@[reducible] noncomputable def ec53842_1252_1_1645 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 950737949639244690543631748020317560) ec53842_1252_1_1227

@[reducible] noncomputable def ec53842_1252_1_1646 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2140871539058939821703489597506278540679053312) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2140871539058939821703489597506278540679053312) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2140871539058939821703489597506278540679053312) (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2140871539058939821703489597506278540679053312))

@[reducible] noncomputable def ec53842_1252_1_1647 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4835703278458516699086880) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278458516699086880) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4835703278458516699086880) (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4835703278458516699086880))

@[reducible] noncomputable def ec53842_1252_1_1649 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 49000660836615138741013749567003868790784) ec53842_1252_1_1046

@[reducible] noncomputable def ec53842_1252_1_1651 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 503944))

@[reducible] noncomputable def ec53842_1252_1_1656 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2535301200335566221169387690465689700) ec53842_1252_1_1287

@[reducible] noncomputable def ec53842_1252_1_1657 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2319450368) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2319450368) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2319450368) (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2319450368))

@[reducible] noncomputable def ec53842_1252_1_1658 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 676) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 676) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 676) (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 676))

@[reducible] noncomputable def ec53842_1252_1_1661 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 316912650057057350099293700140) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 316912650057057350099293700140) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 316912650057057350099293700140) (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 316912650057057350099293700140))

@[reducible] noncomputable def ec53842_1252_1_1663 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec53842_1252_1_519 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec53842_1252_1_519) :=
  fun (C : Nat) ↦ ec53842_1252_1_684 (ec53842_1252_1_338 C)

@[reducible] noncomputable def ec53842_1252_1_1667 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 158456325028528675049646850008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 158456325028528675049646850008) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 158456325028528675049646850008) (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 158456325028528675049646850008))

@[reducible] noncomputable def ec53842_1252_1_1668 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48357032784585166946304120) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48357032784585166946304120) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 48357032784585166946304120) (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 48357032784585166946304120))

@[reducible] noncomputable def ec53842_1252_1_1670 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680))

@[reducible] noncomputable def ec53842_1252_1_1674 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 332306998941393264965510945419558916) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 332306998941393264965510945419558916) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 332306998941393264965510945419558916) (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 332306998941393264965510945419558916))

@[reducible] noncomputable def ec53842_1252_1_1677 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1208925819614629174771719000800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1208925819614629174771719000800) (nat_lit 1)) :=
  ec53842_1252_1_212 ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1208925819614629174771719000800))

@[reducible] noncomputable def ec53842_1252_1_1681 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3310089766545638466850400064921246918579400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3310089766545638466850400064921246918579400) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3310089766545638466850400064921246918579400) (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3310089766545638466850400064921246918579400))

@[reducible] noncomputable def ec53842_1252_1_1682 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 332124457259796103210141292332005772000) ec53842_1252_1_1126

@[reducible] noncomputable def ec53842_1252_1_1684 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) ec53842_1252_1_1181 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec53842_1252_1_1181

@[reducible] noncomputable def ec53842_1252_1_1686 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  ec53842_1252_1_225 ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

@[reducible] noncomputable def ec53842_1252_1_1690 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10883591223599295816002223550863929053282304) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10883591223599295816002223550863929053282304) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 10883591223599295816002223550863929053282304) (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 10883591223599295816002223550863929053282304))

@[reducible] noncomputable def ec53842_1252_1_1692 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 190658605344196358897279427811492541235300) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 190658605344196358897279427811492541235300) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 190658605344196358897279427811492541235300) (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 190658605344196358897279427811492541235300))

@[reducible] noncomputable def ec53842_1252_1_1693 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5444517870734991237192767348376622333972) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5444517870734991237192767348376622333972) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5444517870734991237192767348376622333972) (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5444517870734991237192767348376622333972))

@[reducible] noncomputable def ec53842_1252_1_1695 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5802843934150220033556480052) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5802843934150220033556480052) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5802843934150220033556480052) (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5802843934150220033556480052))

@[reducible] noncomputable def ec53842_1252_1_1696 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14261045074051188475027602801060) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14261045074051188475027602801060) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14261045074051188475027602801060) (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 14261045074051188475027602801060))

@[reducible] noncomputable def ec53842_1252_1_1697 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4194308) (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4194308))

@[reducible] noncomputable def ec53842_1252_1_1699 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7229376401295482465134849740800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7229376401295482465134849740800) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7229376401295482465134849740800) (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 7229376401295482465134849740800))

@[reducible] noncomputable def ec53842_1252_1_1705 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4835703278458516699086896048) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278458516699086896048) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4835703278458516699086896048) (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4835703278458516699086896048))

@[reducible] noncomputable def ec53842_1252_1_1709 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2369494606444673182552559486000) ec53842_1252_1_1296 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2369494606444673182552559486000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2369494606444673182552559486000) ec53842_1252_1_1296) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2369494606444673182552559486000) ec53842_1252_1_1296

@[reducible] noncomputable def ec53842_1252_1_1711 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 33849922949209616893608014800) ec53842_1252_1_1036

@[reducible] noncomputable def ec53842_1252_1_1712 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 70837317968069817973080068) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 70837317968069817973080068) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 70837317968069817973080068) (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 70837317968069817973080068))

@[reducible] noncomputable def ec53842_1252_1_1713 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24474148811192214834459761967104) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24474148811192214834459761967104) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24474148811192214834459761967104) (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 24474148811192214834459761967104))

@[reducible] noncomputable def ec53842_1252_1_1714 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20615485181679236) ec53842_1252_1_177 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20615485181679236) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20615485181679236) ec53842_1252_1_177) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20615485181679236) ec53842_1252_1_177 ec53842_1252_1_576

@[reducible] noncomputable def ec53842_1252_1_1716 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10128528054038388995581923219210440) ec53842_1252_1_1065

@[reducible] noncomputable def ec53842_1252_1_1721 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4352132950612665029178174806400) ec53842_1252_1_1121

@[reducible] noncomputable def ec53842_1252_1_1722 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_1045

@[reducible] noncomputable def ec53842_1252_1_1723 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 142750238123025875016552055780012) ec53842_1252_1_1210

@[reducible] noncomputable def ec53842_1252_1_1724 :
    (ι : Type) → Fintype ι → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8) ec53842_1252_1_120 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) ec53842_1252_1_120) :=
  fun (ι : Type) (ec_h0 : Fintype ι) ↦ ec53842_1252_1_531 (ec53842_1252_1_558 ι ec_h0)

@[reducible] noncomputable def ec53842_1252_1_1725 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48357032784585166946304012) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48357032784585166946304012) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 48357032784585166946304012) (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 48357032784585166946304012))

@[reducible] noncomputable def ec53842_1252_1_1726 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 13611192907819111256651340604668876161527200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13611192907819111256651340604668876161527200) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 13611192907819111256651340604668876161527200) (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 13611192907819111256651340604668876161527200))

@[reducible] noncomputable def ec53842_1252_1_1730 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14458752802590964930269699481200) ec53842_1252_1_1087 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14458752802590964930269699481200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14458752802590964930269699481200) ec53842_1252_1_1087) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14458752802590964930269699481200) ec53842_1252_1_1087

@[reducible] noncomputable def ec53842_1252_1_1734 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2369494606444673182552559486000) ec53842_1252_1_1296

@[reducible] noncomputable def ec53842_1252_1_1735 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 872305872233851041640412622529434379904500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 872305872233851041640412622529434379904500) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 872305872233851041640412622529434379904500) (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 872305872233851041640412622529434379904500))

@[reducible] noncomputable def ec53842_1252_1_1739 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 158456325028528675049646850028) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 158456325028528675049646850028) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 158456325028528675049646850028) (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 158456325028528675049646850028))

@[reducible] noncomputable def ec53842_1252_1_1744 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 549756076036) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 549756076036) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 549756076036) (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 549756076036))

@[reducible] noncomputable def ec53842_1252_1_1746 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 332124457259796103210141292332006181200) ec53842_1252_1_1156

@[reducible] noncomputable def ec53842_1252_1_1748 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 169249614746048084468043740) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 169249614746048084468043740) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 169249614746048084468043740) (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 169249614746048084468043740))

@[reducible] noncomputable def ec53842_1252_1_1749 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 126752383275035493939602143762186440) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 126752383275035493939602143762186440) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 126752383275035493939602143762186440) (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 126752383275035493939602143762186440))

@[reducible] noncomputable def ec53842_1252_1_1750 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14197686721937199277890067391448208508) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14197686721937199277890067391448208508) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14197686721937199277890067391448208508) (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 14197686721937199277890067391448208508))

@[reducible] noncomputable def ec53842_1252_1_1751 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2901421967075110019452115606000) ec53842_1252_1_1085 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2901421967075110019452115606000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2901421967075110019452115606000) ec53842_1252_1_1085) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2901421967075110019452115606000) ec53842_1252_1_1085

@[reducible] noncomputable def ec53842_1252_1_1753 :
    (ι : Type) → Fintype ι → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  fun (ι : Type) (ec_h0 : Fintype ι) ↦ ec53842_1252_1_225 (ec53842_1252_1_558 ι ec_h0) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

@[reducible] noncomputable def ec53842_1252_1_1754 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24474148811192214834459761967116) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24474148811192214834459761967116) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24474148811192214834459761967116) (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 24474148811192214834459761967116))

@[reducible] noncomputable def ec53842_1252_1_1757 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2140871539058939821703489597506278540679053312) ec53842_1252_1_1059

@[reducible] noncomputable def ec53842_1252_1_1759 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 26296400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26296400) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 26296400) (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 26296400))

@[reducible] noncomputable def ec53842_1252_1_1762 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) ec53842_1252_1_1221 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec53842_1252_1_1221

@[reducible] noncomputable def ec53842_1252_1_1768 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 316907814353778891874657632272) ec53842_1252_1_1055 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 316907814353778891874657632272) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 316907814353778891874657632272) ec53842_1252_1_1055) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 316907814353778891874657632272) ec53842_1252_1_1055

@[reducible] noncomputable def ec53842_1252_1_1769 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 87150978765690771357622953620276300) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 87150978765690771357622953620276300) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 87150978765690771357622953620276300) (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 87150978765690771357622953620276300))

@[reducible] noncomputable def ec53842_1252_1_1771 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) ec53842_1252_1_69 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec53842_1252_1_69) :=
  ec53842_1252_1_511 ec53842_1252_1_576

@[reducible] noncomputable def ec53842_1252_1_1772 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 872305872233851041640412622529441223911200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 872305872233851041640412622529441223911200) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 872305872233851041640412622529441223911200) (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 872305872233851041640412622529441223911200))

@[reducible] noncomputable def ec53842_1252_1_1775 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1352) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1352) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1352) (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1352))

@[reducible] noncomputable def ec53842_1252_1_1776 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1080891692628018582728) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1080891692628018582728) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1080891692628018582728) (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1080891692628018582728))

@[reducible] noncomputable def ec53842_1252_1_1777 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5444517870734991237192767348376622333972) ec53842_1252_1_1019

@[reducible] noncomputable def ec53842_1252_1_1782 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4352132950612665029178174806400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4352132950612665029178174806400) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4352132950612665029178174806400) (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4352132950612665029178174806400))

@[reducible] noncomputable def ec53842_1252_1_1785 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10128528054038388995581923219210440) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10128528054038388995581923219210440) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 10128528054038388995581923219210440) (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 10128528054038388995581923219210440))

@[reducible] noncomputable def ec53842_1252_1_1787 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12237074405596107417229885440004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12237074405596107417229885440004) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12237074405596107417229885440004) (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12237074405596107417229885440004))

@[reducible] noncomputable def ec53842_1252_1_1788 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 332124457259796103210141292332005772000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 332124457259796103210141292332005772000) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 332124457259796103210141292332005772000) (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 332124457259796103210141292332005772000))

@[reducible] noncomputable def ec53842_1252_1_1790 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1951035452224365405039452209157621699911154500) ec53842_1252_1_1115

@[reducible] noncomputable def ec53842_1252_1_1833 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 190658605344196358897279427811492541235300) ec53842_1252_1_1376

@[reducible] noncomputable def ec53842_1252_1_1834 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2176066475306332514589087402000) ec53842_1252_1_1515

@[reducible] noncomputable def ec53842_1252_1_1840 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 120892581961462917480172400) ec53842_1252_1_1377

@[reducible] noncomputable def ec53842_1252_1_1843 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 332124457259796103210141292332006181200) ec53842_1252_1_1746

@[reducible] noncomputable def ec53842_1252_1_1846 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20615485181679236) ec53842_1252_1_1417

@[reducible] noncomputable def ec53842_1252_1_1848 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1951035452224365405039452209157621699911154500) ec53842_1252_1_1790

@[reducible] noncomputable def ec53842_1252_1_1849 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 435213295061266502917818636) ec53842_1252_1_1534

@[reducible] noncomputable def ec53842_1252_1_1856 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 116307449626109512305959039778160291577876) ec53842_1252_1_1435

@[reducible] noncomputable def ec53842_1252_1_1857 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6247538564456075083043115016763868285252403200) ec53842_1252_1_1613

@[reducible] noncomputable def ec53842_1252_1_1858 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 33849922949209616893608014800) ec53842_1252_1_1711

@[reducible] noncomputable def ec53842_1252_1_1863 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2901421967075110019452115606000) ec53842_1252_1_1583

@[reducible] noncomputable def ec53842_1252_1_1871 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1267650598173055508220557280457523300) ec53842_1252_1_1411

@[reducible] noncomputable def ec53842_1252_1_1873 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5444517870734991237192767348376622333972) ec53842_1252_1_1777

@[reducible] noncomputable def ec53842_1252_1_1874 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 217780714829400616626524188132486102384640) ec53842_1252_1_1431

@[reducible] noncomputable def ec53842_1252_1_1875 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40) ec53842_1252_1_1607

@[reducible] noncomputable def ec53842_1252_1_1876 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec53842_1252_1_62 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec53842_1252_1_62) :=
  ec53842_1252_1_539 ec53842_1252_1_927

@[reducible] noncomputable def ec53842_1252_1_1881 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 52612451669628661686064993776) ec53842_1252_1_1574

@[reducible] noncomputable def ec53842_1252_1_1882 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3600127704648171500445806374896543088) ec53842_1252_1_1469

@[reducible] noncomputable def ec53842_1252_1_1883 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20763508359450288047528906652204634295600) ec53842_1252_1_1466

@[reducible] noncomputable def ec53842_1252_1_1887 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 126752383275035493939602143762186440) ec53842_1252_1_1637

@[reducible] noncomputable def ec53842_1252_1_1889 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 950737949639244690543631748020317560) ec53842_1252_1_1645

@[reducible] noncomputable def ec53842_1252_1_1892 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2901421967075110019452115606000) ec53842_1252_1_1583 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2901421967075110019452115606000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2901421967075110019452115606000) ec53842_1252_1_1583) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2901421967075110019452115606000) ec53842_1252_1_1583

@[reducible] noncomputable def ec53842_1252_1_1903 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11968365614184828830239969700) ec53842_1252_1_1631

@[reducible] noncomputable def ec53842_1252_1_1908 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4352132950612665029178174806400) ec53842_1252_1_1721

@[reducible] noncomputable def ec53842_1252_1_1911 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2140871539058939821703489597506278540679053312) ec53842_1252_1_1757

@[reducible] noncomputable def ec53842_1252_1_1920 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2369494606444673182552559486000) ec53842_1252_1_1734 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2369494606444673182552559486000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2369494606444673182552559486000) ec53842_1252_1_1734) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2369494606444673182552559486000) ec53842_1252_1_1734

@[reducible] noncomputable def ec53842_1252_1_1921 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 872305872233851041640412622529441223911200) ec53842_1252_1_1387

@[reducible] noncomputable def ec53842_1252_1_1924 :
    (ι : Type) → Fintype ι → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec53842_1252_1_519 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec53842_1252_1_519) :=
  fun (ι : Type) (ec_h0 : Fintype ι) ↦ ec53842_1252_1_684 (ec53842_1252_1_558 ι ec_h0)

@[reducible] noncomputable def ec53842_1252_1_1939 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3486039150627630854304923914368) ec53842_1252_1_1464

@[reducible] noncomputable def ec53842_1252_1_1940 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec53842_1252_1_62 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec53842_1252_1_62) :=
  ec53842_1252_1_539 ec53842_1252_1_859

@[reducible] noncomputable def ec53842_1252_1_1948 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 311537811512089657728718793760513196052) ec53842_1252_1_1606 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 311537811512089657728718793760513196052) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 311537811512089657728718793760513196052) ec53842_1252_1_1606) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 311537811512089657728718793760513196052) ec53842_1252_1_1606

@[reducible] noncomputable def ec53842_1252_1_1955 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 311537811512089657728718793760513196052) ec53842_1252_1_1606

@[reducible] noncomputable def ec53842_1252_1_1956 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 104) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 104) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 104) (nat_lit 1) ec53842_1252_1_984 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 104))

@[reducible] noncomputable def ec53842_1252_1_1964 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2535301200335566221169387691409408100) ec53842_1252_1_1406 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2535301200335566221169387691409408100) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2535301200335566221169387691409408100) ec53842_1252_1_1406) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2535301200335566221169387691409408100) ec53842_1252_1_1406

@[reducible] noncomputable def ec53842_1252_1_1971 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  ec53842_1252_1_225 ec53842_1252_1_927 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

@[reducible] noncomputable def ec53842_1252_1_1974 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4792181948952390048795074340884) ec53842_1252_1_1541

@[reducible] noncomputable def ec53842_1252_1_1981 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2535301200335566221169387691409408100) ec53842_1252_1_1406

@[reducible] noncomputable def ec53842_1252_1_1984 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 380295175232765542011110737314156) ec53842_1252_1_1364

@[reducible] noncomputable def ec53842_1252_1_1985 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_1722

@[reducible] noncomputable def ec53842_1252_1_1991 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3310089766545638466850400064921246918579400) ec53842_1252_1_1425

@[reducible] noncomputable def ec53842_1252_1_1994 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14197686721937199277890067391448208508) ec53842_1252_1_1603

@[reducible] noncomputable def ec53842_1252_1_1997 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 142750238123025875016552055780012) ec53842_1252_1_1723

@[reducible] noncomputable def ec53842_1252_1_1998 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 653336699970331114869681998042718005170274304) ec53842_1252_1_1540

@[reducible] noncomputable def ec53842_1252_1_1999 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2535301200335566221169387690465689700) ec53842_1252_1_1656

@[reducible] noncomputable def ec53842_1252_1_2000 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5270916573519783202004673083600) ec53842_1252_1_1457

@[reducible] noncomputable def ec53842_1252_1_2004 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1208925819614629174771719000800) ec53842_1252_1_1375

@[reducible] noncomputable def ec53842_1252_1_2005 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) ec53842_1252_1_69 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec53842_1252_1_69) :=
  ec53842_1252_1_511 ec53842_1252_1_927

@[reducible] noncomputable def ec53842_1252_1_2013 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13611192907819111256651340604668876161527200) ec53842_1252_1_1374

@[reducible] noncomputable def ec53842_1252_1_2016 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 87150978765690771357622953620276300) ec53842_1252_1_1600

@[reducible] noncomputable def ec53842_1252_1_2023 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 332124457259796103210141292332005772000) ec53842_1252_1_1682

@[reducible] noncomputable def ec53842_1252_1_2024 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 517201444892498625819050619845012173948) ec53842_1252_1_1428

@[reducible] noncomputable def ec53842_1252_1_2025 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14458752802590964930269699481200) ec53842_1252_1_1624 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14458752802590964930269699481200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14458752802590964930269699481200) ec53842_1252_1_1624) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14458752802590964930269699481200) ec53842_1252_1_1624

@[reducible] noncomputable def ec53842_1252_1_2026 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1208925819614629174771719000800) ec53842_1252_1_1375 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1208925819614629174771719000800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1208925819614629174771719000800) ec53842_1252_1_1375) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1208925819614629174771719000800) ec53842_1252_1_1375

@[reducible] noncomputable def ec53842_1252_1_2029 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 136) ec53842_1252_1_1544

@[reducible] noncomputable def ec53842_1252_1_2032 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 316907814353778891874657632272) ec53842_1252_1_1467 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 316907814353778891874657632272) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 316907814353778891874657632272) ec53842_1252_1_1467) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 316907814353778891874657632272) ec53842_1252_1_1467

@[reducible] noncomputable def ec53842_1252_1_2043 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2535301200335566221169387690360832100) ec53842_1252_1_1608

@[reducible] noncomputable def ec53842_1252_1_2047 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10128528054038388995581923219210440) ec53842_1252_1_1716

@[reducible] noncomputable def ec53842_1252_1_2049 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1426102089553479618244409426084) ec53842_1252_1_1535

@[reducible] noncomputable def ec53842_1252_1_2057 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14458752802590964930269699481200) ec53842_1252_1_1624

@[reducible] noncomputable def ec53842_1252_1_2058 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  ec53842_1252_1_225 ec53842_1252_1_859 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

@[reducible] noncomputable def ec53842_1252_1_2062 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (nat_lit 1)) :=
  ec53842_1252_1_89 ec53842_1252_1_927 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16))

@[reducible] noncomputable def ec53842_1252_1_2063 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 11968365614184828830239969700) ec53842_1252_1_1631 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 11968365614184828830239969700) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11968365614184828830239969700) ec53842_1252_1_1631) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 11968365614184828830239969700) ec53842_1252_1_1631

@[reducible] noncomputable def ec53842_1252_1_2064 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10883591223599295816002223550863929053282304) ec53842_1252_1_1372

@[reducible] noncomputable def ec53842_1252_1_2065 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 169249614746048084468043740) ec53842_1252_1_1443

@[reducible] noncomputable def ec53842_1252_1_2068 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 120892581961462917480172400) ec53842_1252_1_1377 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 120892581961462917480172400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 120892581961462917480172400) ec53842_1252_1_1377) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 120892581961462917480172400) ec53842_1252_1_1377

@[reducible] noncomputable def ec53842_1252_1_2073 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2369494606444673182552559486000) ec53842_1252_1_1734

@[reducible] noncomputable def ec53842_1252_1_2075 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 49000660836615138741013749567003868790784) ec53842_1252_1_1649

@[reducible] noncomputable def ec53842_1252_1_2078 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 316907814353778891874657632272) ec53842_1252_1_1467

@[reducible] noncomputable def ec53842_1252_1_2093 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 332306998941393264965510945419558916) ec53842_1252_1_1618

@[reducible] noncomputable def ec53842_1252_1_2098 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83369143549551913809252967399098625141191480000) ec53842_1252_1_1455

@[reducible] noncomputable def ec53842_1252_1_2099 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20615485181679236) ec53842_1252_1_1417 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20615485181679236) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20615485181679236) ec53842_1252_1_1417) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20615485181679236) ec53842_1252_1_1417

@[reducible] noncomputable def ec53842_1252_1_2101 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 872305872233851041640412622529434379904500) ec53842_1252_1_1383

@[reducible] noncomputable def ec53842_1252_1_2106 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (C : Nat) ↦ ec53842_1252_1_553 (ec53842_1252_1_1211 C)

@[reducible] noncomputable def ec53842_1252_1_2115 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (c : Nat) ↦ ec53842_1252_1_553 (ec53842_1252_1_1277 c)

@[reducible] noncomputable def ec53842_1252_1_2133 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 316907814353778891874657632272) ec53842_1252_1_2078

@[reducible] noncomputable def ec53842_1252_1_2134 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 380295175232765542011110737314156) ec53842_1252_1_1984

@[reducible] noncomputable def ec53842_1252_1_2139 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 217780714829400616626524188132486102384640) ec53842_1252_1_1874

@[reducible] noncomputable def ec53842_1252_1_2141 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14197686721937199277890067391448208508) ec53842_1252_1_1994

@[reducible] noncomputable def ec53842_1252_1_2142 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 872305872233851041640412622529434379904500) ec53842_1252_1_2101

@[reducible] noncomputable def ec53842_1252_1_2143 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2369494606444673182552559486000) ec53842_1252_1_2073 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2369494606444673182552559486000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2369494606444673182552559486000) ec53842_1252_1_2073) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2369494606444673182552559486000) ec53842_1252_1_2073

@[reducible] noncomputable def ec53842_1252_1_2147 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 950737949639244690543631748020317560) ec53842_1252_1_1889

@[reducible] noncomputable def ec53842_1252_1_2149 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4792181948952390048795074340884) ec53842_1252_1_1974

@[reducible] noncomputable def ec53842_1252_1_2151 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5444517870734991237192767348376622333972) ec53842_1252_1_1873

@[reducible] noncomputable def ec53842_1252_1_2152 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 316907814353778891874657632272) ec53842_1252_1_2078 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 316907814353778891874657632272) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 316907814353778891874657632272) ec53842_1252_1_2078) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 316907814353778891874657632272) ec53842_1252_1_2078

@[reducible] noncomputable def ec53842_1252_1_2155 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 316907814353778891874657632272) ec53842_1252_1_395 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 316907814353778891874657632272) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 316907814353778891874657632272) ec53842_1252_1_395) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 316907814353778891874657632272) ec53842_1252_1_395 ec53842_1252_1_859

@[reducible] noncomputable def ec53842_1252_1_2160 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20763508359450288047528906652204634295600) ec53842_1252_1_1883

@[reducible] noncomputable def ec53842_1252_1_2162 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 142750238123025875016552055780012) ec53842_1252_1_1997

@[reducible] noncomputable def ec53842_1252_1_2163 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3600127704648171500445806374896543088) ec53842_1252_1_1882

@[reducible] noncomputable def ec53842_1252_1_2164 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 653336699970331114869681998042718005170274304) ec53842_1252_1_1998

@[reducible] noncomputable def ec53842_1252_1_2169 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 332124457259796103210141292332006181200) ec53842_1252_1_1843

@[reducible] noncomputable def ec53842_1252_1_2170 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2140871539058939821703489597506278540679053312) ec53842_1252_1_1911

@[reducible] noncomputable def ec53842_1252_1_2171 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 136) ec53842_1252_1_2029

@[reducible] noncomputable def ec53842_1252_1_2177 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14458752802590964930269699481200) ec53842_1252_1_2057 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14458752802590964930269699481200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14458752802590964930269699481200) ec53842_1252_1_2057) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14458752802590964930269699481200) ec53842_1252_1_2057

@[reducible] noncomputable def ec53842_1252_1_2178 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1951035452224365405039452209157621699911154500) ec53842_1252_1_1848

@[reducible] noncomputable def ec53842_1252_1_2182 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6247538564456075083043115016763868285252403200) ec53842_1252_1_1857

@[reducible] noncomputable def ec53842_1252_1_2185 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4352132950612665029178174806400) ec53842_1252_1_1908

@[reducible] noncomputable def ec53842_1252_1_2187 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13611192907819111256651340604668876161527200) ec53842_1252_1_2013

@[reducible] noncomputable def ec53842_1252_1_2188 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 116307449626109512305959039778160291577876) ec53842_1252_1_1856

@[reducible] noncomputable def ec53842_1252_1_2190 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 33849922949209616893608014800) ec53842_1252_1_1858

@[reducible] noncomputable def ec53842_1252_1_2198 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2901421967075110019452115606000) ec53842_1252_1_1863 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2901421967075110019452115606000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2901421967075110019452115606000) ec53842_1252_1_1863) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2901421967075110019452115606000) ec53842_1252_1_1863

@[reducible] noncomputable def ec53842_1252_1_2202 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20615485181679236) ec53842_1252_1_1846

@[reducible] noncomputable def ec53842_1252_1_2205 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 311537811512089657728718793760513196052) ec53842_1252_1_1955

@[reducible] noncomputable def ec53842_1252_1_2206 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1208925819614629174771719000800) ec53842_1252_1_2004 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1208925819614629174771719000800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1208925819614629174771719000800) ec53842_1252_1_2004) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1208925819614629174771719000800) ec53842_1252_1_2004

@[reducible] noncomputable def ec53842_1252_1_2209 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1426102089553479618244409426084) ec53842_1252_1_2049

@[reducible] noncomputable def ec53842_1252_1_2210 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 872305872233851041640412622529441223911200) ec53842_1252_1_1921

@[reducible] noncomputable def ec53842_1252_1_2213 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2369494606444673182552559486000) ec53842_1252_1_2073

@[reducible] noncomputable def ec53842_1252_1_2215 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 190658605344196358897279427811492541235300) ec53842_1252_1_1833

@[reducible] noncomputable def ec53842_1252_1_2219 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 49000660836615138741013749567003868790784) ec53842_1252_1_2075

@[reducible] noncomputable def ec53842_1252_1_2220 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 120892581961462917480172400) ec53842_1252_1_1840

@[reducible] noncomputable def ec53842_1252_1_2222 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2535301200335566221169387690465689700) ec53842_1252_1_1999

@[reducible] noncomputable def ec53842_1252_1_2233 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 52612451669628661686064993776) ec53842_1252_1_1881

@[reducible] noncomputable def ec53842_1252_1_2244 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20615485181679236) ec53842_1252_1_1846 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20615485181679236) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20615485181679236) ec53842_1252_1_1846) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20615485181679236) ec53842_1252_1_1846

@[reducible] noncomputable def ec53842_1252_1_2246 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14458752802590964930269699481200) ec53842_1252_1_2057

@[reducible] noncomputable def ec53842_1252_1_2247 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3310089766545638466850400064921246918579400) ec53842_1252_1_1991

@[reducible] noncomputable def ec53842_1252_1_2249 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5270916573519783202004673083600) ec53842_1252_1_2000

@[reducible] noncomputable def ec53842_1252_1_2253 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 435213295061266502917818636) ec53842_1252_1_1849

@[reducible] noncomputable def ec53842_1252_1_2265 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 311537811512089657728718793760513196052) ec53842_1252_1_1955 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 311537811512089657728718793760513196052) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 311537811512089657728718793760513196052) ec53842_1252_1_1955) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 311537811512089657728718793760513196052) ec53842_1252_1_1955

@[reducible] noncomputable def ec53842_1252_1_2270 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2535301200335566221169387690360832100) ec53842_1252_1_2043

@[reducible] noncomputable def ec53842_1252_1_2272 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 11968365614184828830239969700) ec53842_1252_1_1903 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 11968365614184828830239969700) ec53842_1252_1_1903

@[reducible] noncomputable def ec53842_1252_1_2276 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 332306998941393264965510945419558916) ec53842_1252_1_2093

@[reducible] noncomputable def ec53842_1252_1_2280 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2535301200335566221169387691409408100) ec53842_1252_1_1981

@[reducible] noncomputable def ec53842_1252_1_2281 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 517201444892498625819050619845012173948) ec53842_1252_1_2024

@[reducible] noncomputable def ec53842_1252_1_2283 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 120892581961462917480172400) ec53842_1252_1_1840 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 120892581961462917480172400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 120892581961462917480172400) ec53842_1252_1_1840) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 120892581961462917480172400) ec53842_1252_1_1840

@[reducible] noncomputable def ec53842_1252_1_2284 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 87150978765690771357622953620276300) ec53842_1252_1_2016

@[reducible] noncomputable def ec53842_1252_1_2290 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 126752383275035493939602143762186440) ec53842_1252_1_1887

@[reducible] noncomputable def ec53842_1252_1_2301 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10128528054038388995581923219210440) ec53842_1252_1_2047

@[reducible] noncomputable def ec53842_1252_1_2304 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83888720) ec53842_1252_1_406 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83888720) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83888720) ec53842_1252_1_406) :=
  ec53842_1252_1_649 ec53842_1252_1_984

@[reducible] noncomputable def ec53842_1252_1_2305 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2901421967075110019452115606000) ec53842_1252_1_1863

@[reducible] noncomputable def ec53842_1252_1_2306 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10883591223599295816002223550863929053282304) ec53842_1252_1_2064

@[reducible] noncomputable def ec53842_1252_1_2307 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83369143549551913809252967399098625141191480000) ec53842_1252_1_2098

@[reducible] noncomputable def ec53842_1252_1_2308 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2176066475306332514589087402000) ec53842_1252_1_1834

@[reducible] noncomputable def ec53842_1252_1_2310 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3486039150627630854304923914368) ec53842_1252_1_1939

@[reducible] noncomputable def ec53842_1252_1_2313 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1208925819614629174771719000800) ec53842_1252_1_2004

@[reducible] noncomputable def ec53842_1252_1_2315 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 332124457259796103210141292332005772000) ec53842_1252_1_2023

@[reducible] noncomputable def ec53842_1252_1_2316 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 169249614746048084468043740) ec53842_1252_1_2065

@[reducible] noncomputable def ec53842_1252_1_2320 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1267650598173055508220557280457523300) ec53842_1252_1_1871

@[reducible] noncomputable def ec53842_1252_1_2327 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2535301200335566221169387691409408100) ec53842_1252_1_1981 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2535301200335566221169387691409408100) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2535301200335566221169387691409408100) ec53842_1252_1_1981) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2535301200335566221169387691409408100) ec53842_1252_1_1981

@[reducible] noncomputable def ec53842_1252_1_2329 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40) ec53842_1252_1_1875

@[reducible] noncomputable def ec53842_1252_1_2331 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) ec53842_1252_1_464 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec53842_1252_1_464) :=
  ec53842_1252_1_841 ec53842_1252_1_859

@[reducible] noncomputable def ec53842_1252_1_2336 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_1985

@[reducible] noncomputable def ec53842_1252_1_2353 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_2313

@[reducible] noncomputable def ec53842_1252_1_2354 :
    (ι : Type) → Fintype ι → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (ι : Type) (ec_h0 : Fintype ι) ↦ ec53842_1252_1_553 (ec53842_1252_1_1617 ι ec_h0)

@[reducible] noncomputable def ec53842_1252_1_2358 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_2313

@[reducible] noncomputable def ec53842_1252_1_2361 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2369494606444673182552559486000) ec53842_1252_1_2213

@[reducible] noncomputable def ec53842_1252_1_2364 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 126752383275035493939602143762186440) ec53842_1252_1_2290

@[reducible] noncomputable def ec53842_1252_1_2366 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2535301200335566221169387690360832100) ec53842_1252_1_2270

@[reducible] noncomputable def ec53842_1252_1_2370 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13611192907819111256651340604668876161527200) ec53842_1252_1_2187

@[reducible] noncomputable def ec53842_1252_1_2373 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 332124457259796103210141292332006181200) ec53842_1252_1_2169

@[reducible] noncomputable def ec53842_1252_1_2375 :
    Nat :=
  ec53842_1252_1_2353 (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_2376 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 653336699970331114869681998042718005170274304) ec53842_1252_1_2164

@[reducible] noncomputable def ec53842_1252_1_2378 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 316907814353778891874657632272) ec53842_1252_1_2133 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 316907814353778891874657632272) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 316907814353778891874657632272) ec53842_1252_1_2133) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 316907814353778891874657632272) ec53842_1252_1_2133

@[reducible] noncomputable def ec53842_1252_1_2382 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2535301200335566221169387691409408100) ec53842_1252_1_2280 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2535301200335566221169387691409408100) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2535301200335566221169387691409408100) ec53842_1252_1_2280) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2535301200335566221169387691409408100) ec53842_1252_1_2280

@[reducible] noncomputable def ec53842_1252_1_2386 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14458752802590964930269699481200) ec53842_1252_1_2246 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 14458752802590964930269699481200) ec53842_1252_1_2246

@[reducible] noncomputable def ec53842_1252_1_2392 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2901421967075110019452115606000) ec53842_1252_1_2305 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2901421967075110019452115606000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2901421967075110019452115606000) ec53842_1252_1_2305) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2901421967075110019452115606000) ec53842_1252_1_2305

@[reducible] noncomputable def ec53842_1252_1_2393 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2535301200335566221169387691409408100) ec53842_1252_1_2280

@[reducible] noncomputable def ec53842_1252_1_2396 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 435213295061266502917818636) ec53842_1252_1_2253

@[reducible] noncomputable def ec53842_1252_1_2400 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 332306998941393264965510945419558916) ec53842_1252_1_2276

@[reducible] noncomputable def ec53842_1252_1_2408 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 311537811512089657728718793760513196052) ec53842_1252_1_2205 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 311537811512089657728718793760513196052) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 311537811512089657728718793760513196052) ec53842_1252_1_2205) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 311537811512089657728718793760513196052) ec53842_1252_1_2205

@[reducible] noncomputable def ec53842_1252_1_2409 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40) ec53842_1252_1_2329

@[reducible] noncomputable def ec53842_1252_1_2413 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_2336

@[reducible] noncomputable def ec53842_1252_1_2415 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4792181948952390048795074340884) ec53842_1252_1_2149

@[reducible] noncomputable def ec53842_1252_1_2416 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10883591223599295816002223550863929053282304) ec53842_1252_1_2306

@[reducible] noncomputable def ec53842_1252_1_2417 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 217780714829400616626524188132486102384640) ec53842_1252_1_2139

@[reducible] noncomputable def ec53842_1252_1_2422 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 316907814353778891874657632272) ec53842_1252_1_2133

@[reducible] noncomputable def ec53842_1252_1_2423 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 33849922949209616893608014800) ec53842_1252_1_2190

@[reducible] noncomputable def ec53842_1252_1_2426 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4352132950612665029178174806400) ec53842_1252_1_2185

@[reducible] noncomputable def ec53842_1252_1_2432 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1951035452224365405039452209157621699911154500) ec53842_1252_1_2178

@[reducible] noncomputable def ec53842_1252_1_2434 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2535301200335566221169387690465689700) ec53842_1252_1_2222

@[reducible] noncomputable def ec53842_1252_1_2435 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 872305872233851041640412622529441223911200) ec53842_1252_1_2210

@[reducible] noncomputable def ec53842_1252_1_2445 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 87150978765690771357622953620276300) ec53842_1252_1_2284

@[reducible] noncomputable def ec53842_1252_1_2455 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2901421967075110019452115606000) ec53842_1252_1_2305

@[reducible] noncomputable def ec53842_1252_1_2457 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 872305872233851041640412622529434379904500) ec53842_1252_1_2142

@[reducible] noncomputable def ec53842_1252_1_2458 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1208925819614629174771719000800) ec53842_1252_1_2313 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1208925819614629174771719000800) ec53842_1252_1_2313

@[reducible] noncomputable def ec53842_1252_1_2465 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5270916573519783202004673083600) ec53842_1252_1_2249

@[reducible] noncomputable def ec53842_1252_1_2466 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3600127704648171500445806374896543088) ec53842_1252_1_2163

@[reducible] noncomputable def ec53842_1252_1_2470 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2369494606444673182552559486000) ec53842_1252_1_2213 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2369494606444673182552559486000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2369494606444673182552559486000) ec53842_1252_1_2213) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2369494606444673182552559486000) ec53842_1252_1_2213

@[reducible] noncomputable def ec53842_1252_1_2473 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2176066475306332514589087402000) ec53842_1252_1_2308

@[reducible] noncomputable def ec53842_1252_1_2478 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3310089766545638466850400064921246918579400) ec53842_1252_1_2247

@[reducible] noncomputable def ec53842_1252_1_2480 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20615485181679236) ec53842_1252_1_2202

@[reducible] noncomputable def ec53842_1252_1_2482 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83369143549551913809252967399098625141191480000) ec53842_1252_1_2307

@[reducible] noncomputable def ec53842_1252_1_2485 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10128528054038388995581923219210440) ec53842_1252_1_2301

@[reducible] noncomputable def ec53842_1252_1_2491 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 190658605344196358897279427811492541235300) ec53842_1252_1_2215

@[reducible] noncomputable def ec53842_1252_1_2495 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3486039150627630854304923914368) ec53842_1252_1_2310

@[reducible] noncomputable def ec53842_1252_1_2496 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 517201444892498625819050619845012173948) ec53842_1252_1_2281

@[reducible] noncomputable def ec53842_1252_1_2498 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 311537811512089657728718793760513196052) ec53842_1252_1_2205

@[reducible] noncomputable def ec53842_1252_1_2505 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 142750238123025875016552055780012) ec53842_1252_1_2162

@[reducible] noncomputable def ec53842_1252_1_2506 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 169249614746048084468043740) ec53842_1252_1_2316

@[reducible] noncomputable def ec53842_1252_1_2507 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 120892581961462917480172400) ec53842_1252_1_2220 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 120892581961462917480172400) ec53842_1252_1_2220

@[reducible] noncomputable def ec53842_1252_1_2508 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5444517870734991237192767348376622333972) ec53842_1252_1_2151

@[reducible] noncomputable def ec53842_1252_1_2509 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14197686721937199277890067391448208508) ec53842_1252_1_2141

@[reducible] noncomputable def ec53842_1252_1_2510 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 49000660836615138741013749567003868790784) ec53842_1252_1_2219

@[reducible] noncomputable def ec53842_1252_1_2514 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1426102089553479618244409426084) ec53842_1252_1_2209

@[reducible] noncomputable def ec53842_1252_1_2515 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 950737949639244690543631748020317560) ec53842_1252_1_2147

@[reducible] noncomputable def ec53842_1252_1_2516 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 52612451669628661686064993776) ec53842_1252_1_2233

@[reducible] noncomputable def ec53842_1252_1_2527 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 116307449626109512305959039778160291577876) ec53842_1252_1_2188

@[reducible] noncomputable def ec53842_1252_1_2528 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1267650598173055508220557280457523300) ec53842_1252_1_2320

@[reducible] noncomputable def ec53842_1252_1_2533 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20615485181679236) ec53842_1252_1_2202 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20615485181679236) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20615485181679236) ec53842_1252_1_2202) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20615485181679236) ec53842_1252_1_2202

@[reducible] noncomputable def ec53842_1252_1_2535 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6247538564456075083043115016763868285252403200) ec53842_1252_1_2182

@[reducible] noncomputable def ec53842_1252_1_2537 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 332124457259796103210141292332005772000) ec53842_1252_1_2315

@[reducible] noncomputable def ec53842_1252_1_2538 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20763508359450288047528906652204634295600) ec53842_1252_1_2160

@[reducible] noncomputable def ec53842_1252_1_2546 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2140871539058939821703489597506278540679053312) ec53842_1252_1_2170

@[reducible] noncomputable def ec53842_1252_1_2550 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 380295175232765542011110737314156) ec53842_1252_1_2134

@[reducible] noncomputable def ec53842_1252_1_2553 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 136) ec53842_1252_1_2171

@[reducible] noncomputable def ec53842_1252_1_2554 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_2516

@[reducible] noncomputable def ec53842_1252_1_2565 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_2516

@[reducible] noncomputable def ec53842_1252_1_2569 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2535301200335566221169387691409408100) ec53842_1252_1_2393

@[reducible] noncomputable def ec53842_1252_1_2573 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1951035452224365405039452209157621699911154500) ec53842_1252_1_2432

@[reducible] noncomputable def ec53842_1252_1_2578 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40) ec53842_1252_1_2409

@[reducible] noncomputable def ec53842_1252_1_2579 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 316907814353778891874657632272) ec53842_1252_1_2422

@[reducible] noncomputable def ec53842_1252_1_2580 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4352132950612665029178174806400) ec53842_1252_1_2426

@[reducible] noncomputable def ec53842_1252_1_2581 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_2413

@[reducible] noncomputable def ec53842_1252_1_2584 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2369494606444673182552559486000) ec53842_1252_1_2361

@[reducible] noncomputable def ec53842_1252_1_2586 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10883591223599295816002223550863929053282304) ec53842_1252_1_2416

@[reducible] noncomputable def ec53842_1252_1_2588 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 116307449626109512305959039778160291577876) ec53842_1252_1_2527

@[reducible] noncomputable def ec53842_1252_1_2589 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6247538564456075083043115016763868285252403200) ec53842_1252_1_2535

@[reducible] noncomputable def ec53842_1252_1_2591 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83369143549551913809252967399098625141191480000) ec53842_1252_1_2482

@[reducible] noncomputable def ec53842_1252_1_2592 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14197686721937199277890067391448208508) ec53842_1252_1_2509

@[reducible] noncomputable def ec53842_1252_1_2595 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2901421967075110019452115606000) ec53842_1252_1_2455

@[reducible] noncomputable def ec53842_1252_1_2596 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 311537811512089657728718793760513196052) ec53842_1252_1_2498

@[reducible] noncomputable def ec53842_1252_1_2602 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 332124457259796103210141292332005772000) ec53842_1252_1_2537

@[reducible] noncomputable def ec53842_1252_1_2609 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 872305872233851041640412622529434379904500) ec53842_1252_1_2457

@[reducible] noncomputable def ec53842_1252_1_2612 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3486039150627630854304923914368) ec53842_1252_1_2495

@[reducible] noncomputable def ec53842_1252_1_2613 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 136) ec53842_1252_1_2553

@[reducible] noncomputable def ec53842_1252_1_2616 :
    Nat :=
  ec53842_1252_1_2565 (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_2617 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 126752383275035493939602143762186440) ec53842_1252_1_2364

@[reducible] noncomputable def ec53842_1252_1_2619 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3310089766545638466850400064921246918579400) ec53842_1252_1_2478

@[reducible] noncomputable def ec53842_1252_1_2624 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20615485181679236) ec53842_1252_1_2480 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20615485181679236) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20615485181679236) ec53842_1252_1_2480) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20615485181679236) ec53842_1252_1_2480

@[reducible] noncomputable def ec53842_1252_1_2625 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5270916573519783202004673083600) ec53842_1252_1_2465

@[reducible] noncomputable def ec53842_1252_1_2627 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2140871539058939821703489597506278540679053312) ec53842_1252_1_2546

@[reducible] noncomputable def ec53842_1252_1_2628 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 311537811512089657728718793760513196052) ec53842_1252_1_2498 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 311537811512089657728718793760513196052) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 311537811512089657728718793760513196052) ec53842_1252_1_2498) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 311537811512089657728718793760513196052) ec53842_1252_1_2498

@[reducible] noncomputable def ec53842_1252_1_2629 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20763508359450288047528906652204634295600) ec53842_1252_1_2538

@[reducible] noncomputable def ec53842_1252_1_2631 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 332306998941393264965510945419558916) ec53842_1252_1_2400

@[reducible] noncomputable def ec53842_1252_1_2639 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 87150978765690771357622953620276300) ec53842_1252_1_2445

@[reducible] noncomputable def ec53842_1252_1_2640 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2176066475306332514589087402000) ec53842_1252_1_2473

@[reducible] noncomputable def ec53842_1252_1_2642 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4792181948952390048795074340884) ec53842_1252_1_2415

@[reducible] noncomputable def ec53842_1252_1_2644 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 169249614746048084468043740) ec53842_1252_1_2506

@[reducible] noncomputable def ec53842_1252_1_2646 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2535301200335566221169387690360832100) ec53842_1252_1_2366

@[reducible] noncomputable def ec53842_1252_1_2650 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 49000660836615138741013749567003868790784) ec53842_1252_1_2510

@[reducible] noncomputable def ec53842_1252_1_2657 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 316907814353778891874657632272) ec53842_1252_1_2422 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 316907814353778891874657632272) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 316907814353778891874657632272) ec53842_1252_1_2422) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 316907814353778891874657632272) ec53842_1252_1_2422

@[reducible] noncomputable def ec53842_1252_1_2663 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1267650598173055508220557280457523300) ec53842_1252_1_2528

@[reducible] noncomputable def ec53842_1252_1_2664 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 142750238123025875016552055780012) ec53842_1252_1_2505

@[reducible] noncomputable def ec53842_1252_1_2665 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10128528054038388995581923219210440) ec53842_1252_1_2485

@[reducible] noncomputable def ec53842_1252_1_2669 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1426102089553479618244409426084) ec53842_1252_1_2514

@[reducible] noncomputable def ec53842_1252_1_2670 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2369494606444673182552559486000) ec53842_1252_1_2361 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2369494606444673182552559486000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2369494606444673182552559486000) ec53842_1252_1_2361) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2369494606444673182552559486000) ec53842_1252_1_2361

@[reducible] noncomputable def ec53842_1252_1_2671 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 217780714829400616626524188132486102384640) ec53842_1252_1_2417

@[reducible] noncomputable def ec53842_1252_1_2675 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5444517870734991237192767348376622333972) ec53842_1252_1_2508

@[reducible] noncomputable def ec53842_1252_1_2676 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 872305872233851041640412622529441223911200) ec53842_1252_1_2435

@[reducible] noncomputable def ec53842_1252_1_2677 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2535301200335566221169387690465689700) ec53842_1252_1_2434

@[reducible] noncomputable def ec53842_1252_1_2678 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 33849922949209616893608014800) ec53842_1252_1_2423

@[reducible] noncomputable def ec53842_1252_1_2679 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3600127704648171500445806374896543088) ec53842_1252_1_2466

@[reducible] noncomputable def ec53842_1252_1_2682 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 517201444892498625819050619845012173948) ec53842_1252_1_2496

@[reducible] noncomputable def ec53842_1252_1_2683 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 435213295061266502917818636) ec53842_1252_1_2396

@[reducible] noncomputable def ec53842_1252_1_2685 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 380295175232765542011110737314156) ec53842_1252_1_2550

@[reducible] noncomputable def ec53842_1252_1_2697 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 653336699970331114869681998042718005170274304) ec53842_1252_1_2376

@[reducible] noncomputable def ec53842_1252_1_2698 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20615485181679236) ec53842_1252_1_2480

@[reducible] noncomputable def ec53842_1252_1_2702 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2535301200335566221169387691409408100) ec53842_1252_1_2393 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2535301200335566221169387691409408100) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2535301200335566221169387691409408100) ec53842_1252_1_2393) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2535301200335566221169387691409408100) ec53842_1252_1_2393

@[reducible] noncomputable def ec53842_1252_1_2703 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2901421967075110019452115606000) ec53842_1252_1_2455 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2901421967075110019452115606000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2901421967075110019452115606000) ec53842_1252_1_2455) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2901421967075110019452115606000) ec53842_1252_1_2455

@[reducible] noncomputable def ec53842_1252_1_2705 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 190658605344196358897279427811492541235300) ec53842_1252_1_2491

@[reducible] noncomputable def ec53842_1252_1_2707 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 332124457259796103210141292332006181200) ec53842_1252_1_2373

@[reducible] noncomputable def ec53842_1252_1_2711 :
    Nat :=
  ec53842_1252_1_2358 ec53842_1252_1_119

@[reducible] noncomputable def ec53842_1252_1_2715 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 950737949639244690543631748020317560) ec53842_1252_1_2515

@[reducible] noncomputable def ec53842_1252_1_2716 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13611192907819111256651340604668876161527200) ec53842_1252_1_2370

@[reducible] noncomputable def ec53842_1252_1_2720 :
    Nat :=
  Nat.mul (nat_lit 30000) ec53842_1252_1_2375

@[reducible] noncomputable def ec53842_1252_1_2727 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2319450368) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2319450368) ec53842_1252_1_196) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2319450368) ec53842_1252_1_196 ec53842_1252_1_330 ec53842_1252_1_1657

@[reducible] noncomputable def ec53842_1252_1_2728 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 168363582464) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 168363582464) ec53842_1252_1_59) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 168363582464) ec53842_1252_1_59 ec53842_1252_1_326 ec53842_1252_1_1501

@[reducible] noncomputable def ec53842_1252_1_2730 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3236) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3236) ec53842_1252_1_223) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3236) ec53842_1252_1_223 ec53842_1252_1_330 ec53842_1252_1_1542

@[reducible] noncomputable def ec53842_1252_1_2733 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_2683

@[reducible] noncomputable def ec53842_1252_1_2734 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3912) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3912) ec53842_1252_1_264) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3912) ec53842_1252_1_264 ec53842_1252_1_340 ec53842_1252_1_1413

@[reducible] noncomputable def ec53842_1252_1_2736 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_2698

@[reducible] noncomputable def ec53842_1252_1_2741 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 26296400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26296400) ec53842_1252_1_243) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 26296400) ec53842_1252_1_243 ec53842_1252_1_326 ec53842_1252_1_1759

@[reducible] noncomputable def ec53842_1252_1_2744 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_2698

@[reducible] noncomputable def ec53842_1252_1_2745 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 317544) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 317544) ec53842_1252_1_211) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 317544) ec53842_1252_1_211 ec53842_1252_1_331 ec53842_1252_1_1601

@[reducible] noncomputable def ec53842_1252_1_2746 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_2683

@[reducible] noncomputable def ec53842_1252_1_2751 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 116307449626109512305959039778160291577876) ec53842_1252_1_2588

@[reducible] noncomputable def ec53842_1252_1_2754 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3310089766545638466850400064921246918579400) ec53842_1252_1_2619

@[reducible] noncomputable def ec53842_1252_1_2756 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6247538564456075083043115016763868285252403200) ec53842_1252_1_2589

@[reducible] noncomputable def ec53842_1252_1_2758 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 169249614746048084468043740) ec53842_1252_1_2644

@[reducible] noncomputable def ec53842_1252_1_2759 :
    Nat :=
  Nat.add (nat_lit 0) ec53842_1252_1_2711

@[reducible] noncomputable def ec53842_1252_1_2760 :
    Nat :=
  ec53842_1252_1_2353 ec53842_1252_1_500

@[reducible] noncomputable def ec53842_1252_1_2761 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4792181948952390048795074340884) ec53842_1252_1_2642

@[reducible] noncomputable def ec53842_1252_1_2763 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 87150978765690771357622953620276300) ec53842_1252_1_2639

@[reducible] noncomputable def ec53842_1252_1_2765 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5444517870734991237192767348376622333972) ec53842_1252_1_2675

@[reducible] noncomputable def ec53842_1252_1_2768 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20615485181679236) ec53842_1252_1_2698 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20615485181679236) ec53842_1252_1_2698

@[reducible] noncomputable def ec53842_1252_1_2769 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 950737949639244690543631748020317560) ec53842_1252_1_2715

@[reducible] noncomputable def ec53842_1252_1_2771 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 316907814353778891874657632272) ec53842_1252_1_2579

@[reducible] noncomputable def ec53842_1252_1_2775 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 142750238123025875016552055780012) ec53842_1252_1_2664

@[reducible] noncomputable def ec53842_1252_1_2776 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 33849922949209616893608014800) ec53842_1252_1_2678

@[reducible] noncomputable def ec53842_1252_1_2777 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14197686721937199277890067391448208508) ec53842_1252_1_2592

@[reducible] noncomputable def ec53842_1252_1_2781 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13611192907819111256651340604668876161527200) ec53842_1252_1_2716

@[reducible] noncomputable def ec53842_1252_1_2784 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 332124457259796103210141292332006181200) ec53842_1252_1_2707

@[reducible] noncomputable def ec53842_1252_1_2787 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 653336699970331114869681998042718005170274304) ec53842_1252_1_2697

@[reducible] noncomputable def ec53842_1252_1_2793 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2176066475306332514589087402000) ec53842_1252_1_2640

@[reducible] noncomputable def ec53842_1252_1_2797 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4352132950612665029178174806400) ec53842_1252_1_2580

@[reducible] noncomputable def ec53842_1252_1_2800 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 332306998941393264965510945419558916) ec53842_1252_1_2631

@[reducible] noncomputable def ec53842_1252_1_2801 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5270916573519783202004673083600) ec53842_1252_1_2625

@[reducible] noncomputable def ec53842_1252_1_2805 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3486039150627630854304923914368) ec53842_1252_1_2612

@[reducible] noncomputable def ec53842_1252_1_2808 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 126752383275035493939602143762186440) ec53842_1252_1_2617

@[reducible] noncomputable def ec53842_1252_1_2809 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2901421967075110019452115606000) ec53842_1252_1_2595

@[reducible] noncomputable def ec53842_1252_1_2810 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2535301200335566221169387691409408100) ec53842_1252_1_2569 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2535301200335566221169387691409408100) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2535301200335566221169387691409408100) ec53842_1252_1_2569) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2535301200335566221169387691409408100) ec53842_1252_1_2569

@[reducible] noncomputable def ec53842_1252_1_2812 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 332124457259796103210141292332005772000) ec53842_1252_1_2602

@[reducible] noncomputable def ec53842_1252_1_2816 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2535301200335566221169387691409408100) ec53842_1252_1_2569

@[reducible] noncomputable def ec53842_1252_1_2817 :
    Nat :=
  ec53842_1252_1_2565 ec53842_1252_1_27

@[reducible] noncomputable def ec53842_1252_1_2818 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 217780714829400616626524188132486102384640) ec53842_1252_1_2671

@[reducible] noncomputable def ec53842_1252_1_2820 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_2581

@[reducible] noncomputable def ec53842_1252_1_2822 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10128528054038388995581923219210440) ec53842_1252_1_2665

@[reducible] noncomputable def ec53842_1252_1_2827 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2140871539058939821703489597506278540679053312) ec53842_1252_1_2627

@[reducible] noncomputable def ec53842_1252_1_2833 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 49000660836615138741013749567003868790784) ec53842_1252_1_2650

@[reducible] noncomputable def ec53842_1252_1_2834 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 517201444892498625819050619845012173948) ec53842_1252_1_2682

@[reducible] noncomputable def ec53842_1252_1_2836 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2369494606444673182552559486000) ec53842_1252_1_2584 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2369494606444673182552559486000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2369494606444673182552559486000) ec53842_1252_1_2584) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2369494606444673182552559486000) ec53842_1252_1_2584

@[reducible] noncomputable def ec53842_1252_1_2838 :
    Nat :=
  Nat.mul (nat_lit 70) ec53842_1252_1_2711

@[reducible] noncomputable def ec53842_1252_1_2840 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3600127704648171500445806374896543088) ec53842_1252_1_2679

@[reducible] noncomputable def ec53842_1252_1_2843 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2535301200335566221169387690465689700) ec53842_1252_1_2677

@[reducible] noncomputable def ec53842_1252_1_2844 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40) ec53842_1252_1_2578

@[reducible] noncomputable def ec53842_1252_1_2849 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 136) ec53842_1252_1_2613

@[reducible] noncomputable def ec53842_1252_1_2850 :
    Nat :=
  ec53842_1252_1_2554 ec53842_1252_1_27

@[reducible] noncomputable def ec53842_1252_1_2851 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 380295175232765542011110737314156) ec53842_1252_1_2685

@[reducible] noncomputable def ec53842_1252_1_2853 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 190658605344196358897279427811492541235300) ec53842_1252_1_2705

@[reducible] noncomputable def ec53842_1252_1_2854 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 316907814353778891874657632272) ec53842_1252_1_2579 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 316907814353778891874657632272) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 316907814353778891874657632272) ec53842_1252_1_2579) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 316907814353778891874657632272) ec53842_1252_1_2579

@[reducible] noncomputable def ec53842_1252_1_2855 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20763508359450288047528906652204634295600) ec53842_1252_1_2629

@[reducible] noncomputable def ec53842_1252_1_2856 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83369143549551913809252967399098625141191480000) ec53842_1252_1_2591

@[reducible] noncomputable def ec53842_1252_1_2862 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1267650598173055508220557280457523300) ec53842_1252_1_2663

@[reducible] noncomputable def ec53842_1252_1_2863 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2901421967075110019452115606000) ec53842_1252_1_2595 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2901421967075110019452115606000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2901421967075110019452115606000) ec53842_1252_1_2595) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2901421967075110019452115606000) ec53842_1252_1_2595

@[reducible] noncomputable def ec53842_1252_1_2868 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 311537811512089657728718793760513196052) ec53842_1252_1_2596

@[reducible] noncomputable def ec53842_1252_1_2869 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 872305872233851041640412622529441223911200) ec53842_1252_1_2676

@[reducible] noncomputable def ec53842_1252_1_2874 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 311537811512089657728718793760513196052) ec53842_1252_1_2596 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 311537811512089657728718793760513196052) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 311537811512089657728718793760513196052) ec53842_1252_1_2596) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 311537811512089657728718793760513196052) ec53842_1252_1_2596

@[reducible] noncomputable def ec53842_1252_1_2878 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1426102089553479618244409426084) ec53842_1252_1_2669

@[reducible] noncomputable def ec53842_1252_1_2881 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 872305872233851041640412622529434379904500) ec53842_1252_1_2609

@[reducible] noncomputable def ec53842_1252_1_2882 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2369494606444673182552559486000) ec53842_1252_1_2584

@[reducible] noncomputable def ec53842_1252_1_2885 :
    Nat :=
  ec53842_1252_1_2358 ec53842_1252_1_500

@[reducible] noncomputable def ec53842_1252_1_2891 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10883591223599295816002223550863929053282304) ec53842_1252_1_2586

@[reducible] noncomputable def ec53842_1252_1_2895 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2535301200335566221169387690360832100) ec53842_1252_1_2646

@[reducible] noncomputable def ec53842_1252_1_2897 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1951035452224365405039452209157621699911154500) ec53842_1252_1_2573

@[reducible] noncomputable def ec53842_1252_1_2901 :
    Nat :=
  ec53842_1252_1_2733 (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_2902 :
    Nat :=
  ec53842_1252_1_2746 (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_2905 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_2844

@[reducible] noncomputable def ec53842_1252_1_2911 :
    (ι : Type) → Fintype ι → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C : Nat) ↦ ec53842_1252_1_225 (ec53842_1252_1_2368 ι ec_h0 C) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

@[reducible] noncomputable def ec53842_1252_1_2913 :
    (ι : Type) → Fintype ι → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) ec53842_1252_1_120) :=
  fun (ι : Type) (ec_h0 : Fintype ι) ↦ ec53842_1252_1_1724 ι ec_h0 ec53842_1252_1_1360

@[reducible] noncomputable def ec53842_1252_1_2915 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_2844

@[reducible] noncomputable def ec53842_1252_1_2919 :
    (ι : Type) → Fintype ι → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 217780714829400616626524188132486102384640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 217780714829400616626524188132486102384640) ec53842_1252_1_56) :=
  fun (ι : Type) (ec_h0 : Fintype ι) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 217780714829400616626524188132486102384640) ec53842_1252_1_56 (ec53842_1252_1_558 ι ec_h0) ec53842_1252_1_1412

@[reducible] noncomputable def ec53842_1252_1_2927 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3600127704648171500445806374896543088) ec53842_1252_1_2840

@[reducible] noncomputable def ec53842_1252_1_2931 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1426102089553479618244409426084) ec53842_1252_1_2878

@[reducible] noncomputable def ec53842_1252_1_2932 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec53842_1252_1_2850

@[reducible] noncomputable def ec53842_1252_1_2935 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 217780714829400616626524188132486102384640) ec53842_1252_1_2818

@[reducible] noncomputable def ec53842_1252_1_2937 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 517201444892498625819050619845012173948) ec53842_1252_1_2834

@[reducible] noncomputable def ec53842_1252_1_2944 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5270916573519783202004673083600) ec53842_1252_1_2801

@[reducible] noncomputable def ec53842_1252_1_2946 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 190658605344196358897279427811492541235300) ec53842_1252_1_2853

@[reducible] noncomputable def ec53842_1252_1_2950 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20763508359450288047528906652204634295600) ec53842_1252_1_2855

@[reducible] noncomputable def ec53842_1252_1_2953 :
    Nat :=
  Nat.mul (nat_lit 18446744073709551616) ec53842_1252_1_2817

@[reducible] noncomputable def ec53842_1252_1_2954 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 316907814353778891874657632272) ec53842_1252_1_2771 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 316907814353778891874657632272) ec53842_1252_1_2771

@[reducible] noncomputable def ec53842_1252_1_2955 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5444517870734991237192767348376622333972) ec53842_1252_1_2765

@[reducible] noncomputable def ec53842_1252_1_2961 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13611192907819111256651340604668876161527200) ec53842_1252_1_2781

@[reducible] noncomputable def ec53842_1252_1_2965 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 169249614746048084468043740) ec53842_1252_1_2758

@[reducible] noncomputable def ec53842_1252_1_2968 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4792181948952390048795074340884) ec53842_1252_1_2761

@[reducible] noncomputable def ec53842_1252_1_2975 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3310089766545638466850400064921246918579400) ec53842_1252_1_2754

@[reducible] noncomputable def ec53842_1252_1_2976 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 136) ec53842_1252_1_2849

@[reducible] noncomputable def ec53842_1252_1_2978 :
    Nat :=
  ec53842_1252_1_2733 ec53842_1252_1_270

@[reducible] noncomputable def ec53842_1252_1_2984 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_2820

@[reducible] noncomputable def ec53842_1252_1_2991 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83369143549551913809252967399098625141191480000) ec53842_1252_1_2856

@[reducible] noncomputable def ec53842_1252_1_2993 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 950737949639244690543631748020317560) ec53842_1252_1_2769

@[reducible] noncomputable def ec53842_1252_1_2994 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2901421967075110019452115606000) ec53842_1252_1_2809

@[reducible] noncomputable def ec53842_1252_1_2995 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 872305872233851041640412622529434379904500) ec53842_1252_1_2881

@[reducible] noncomputable def ec53842_1252_1_2996 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10883591223599295816002223550863929053282304) ec53842_1252_1_2891

@[reducible] noncomputable def ec53842_1252_1_3000 :
    Nat :=
  Nat.add (nat_lit 0) ec53842_1252_1_2850

@[reducible] noncomputable def ec53842_1252_1_3001 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10128528054038388995581923219210440) ec53842_1252_1_2822

@[reducible] noncomputable def ec53842_1252_1_3005 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 33849922949209616893608014800) ec53842_1252_1_2776

@[reducible] noncomputable def ec53842_1252_1_3006 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 142750238123025875016552055780012) ec53842_1252_1_2775

@[reducible] noncomputable def ec53842_1252_1_3008 :
    Nat :=
  Nat.mul (nat_lit 100) ec53842_1252_1_2760

@[reducible] noncomputable def ec53842_1252_1_3011 :
    Nat :=
  ec53842_1252_1_2554 ec53842_1252_1_530

@[reducible] noncomputable def ec53842_1252_1_3012 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 653336699970331114869681998042718005170274304) ec53842_1252_1_2787

@[reducible] noncomputable def ec53842_1252_1_3018 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2901421967075110019452115606000) ec53842_1252_1_2809 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2901421967075110019452115606000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2901421967075110019452115606000) ec53842_1252_1_2809) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2901421967075110019452115606000) ec53842_1252_1_2809

@[reducible] noncomputable def ec53842_1252_1_3022 :
    Nat :=
  ec53842_1252_1_2358 ec53842_1252_1_632

@[reducible] noncomputable def ec53842_1252_1_3023 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 380295175232765542011110737314156) ec53842_1252_1_2851

@[reducible] noncomputable def ec53842_1252_1_3025 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2535301200335566221169387691409408100) ec53842_1252_1_2816

@[reducible] noncomputable def ec53842_1252_1_3027 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 311537811512089657728718793760513196052) ec53842_1252_1_2868

@[reducible] noncomputable def ec53842_1252_1_3032 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2369494606444673182552559486000) ec53842_1252_1_2882 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2369494606444673182552559486000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2369494606444673182552559486000) ec53842_1252_1_2882) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2369494606444673182552559486000) ec53842_1252_1_2882

@[reducible] noncomputable def ec53842_1252_1_3033 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2535301200335566221169387691409408100) ec53842_1252_1_2816 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2535301200335566221169387691409408100) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2535301200335566221169387691409408100) ec53842_1252_1_2816) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2535301200335566221169387691409408100) ec53842_1252_1_2816

@[reducible] noncomputable def ec53842_1252_1_3034 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 332306998941393264965510945419558916) ec53842_1252_1_2800

@[reducible] noncomputable def ec53842_1252_1_3035 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14197686721937199277890067391448208508) ec53842_1252_1_2777

@[reducible] noncomputable def ec53842_1252_1_3037 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2369494606444673182552559486000) ec53842_1252_1_2882

@[reducible] noncomputable def ec53842_1252_1_3044 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6247538564456075083043115016763868285252403200) ec53842_1252_1_2756

@[reducible] noncomputable def ec53842_1252_1_3046 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2535301200335566221169387690465689700) ec53842_1252_1_2843

@[reducible] noncomputable def ec53842_1252_1_3049 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 332124457259796103210141292332005772000) ec53842_1252_1_2812

@[reducible] noncomputable def ec53842_1252_1_3052 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1951035452224365405039452209157621699911154500) ec53842_1252_1_2897

@[reducible] noncomputable def ec53842_1252_1_3057 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 332124457259796103210141292332006181200) ec53842_1252_1_2784

@[reducible] noncomputable def ec53842_1252_1_3058 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 872305872233851041640412622529441223911200) ec53842_1252_1_2869

@[reducible] noncomputable def ec53842_1252_1_3059 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 126752383275035493939602143762186440) ec53842_1252_1_2808

@[reducible] noncomputable def ec53842_1252_1_3061 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4352132950612665029178174806400) ec53842_1252_1_2797

@[reducible] noncomputable def ec53842_1252_1_3070 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1267650598173055508220557280457523300) ec53842_1252_1_2862

@[reducible] noncomputable def ec53842_1252_1_3071 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 116307449626109512305959039778160291577876) ec53842_1252_1_2751

@[reducible] noncomputable def ec53842_1252_1_3074 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 87150978765690771357622953620276300) ec53842_1252_1_2763

@[reducible] noncomputable def ec53842_1252_1_3078 :
    Nat :=
  Nat.mul (nat_lit 2) ec53842_1252_1_2885

@[reducible] noncomputable def ec53842_1252_1_3082 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2535301200335566221169387690360832100) ec53842_1252_1_2895

@[reducible] noncomputable def ec53842_1252_1_3083 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 49000660836615138741013749567003868790784) ec53842_1252_1_2833

@[reducible] noncomputable def ec53842_1252_1_3088 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 311537811512089657728718793760513196052) ec53842_1252_1_2868 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 311537811512089657728718793760513196052) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 311537811512089657728718793760513196052) ec53842_1252_1_2868) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 311537811512089657728718793760513196052) ec53842_1252_1_2868

@[reducible] noncomputable def ec53842_1252_1_3091 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3486039150627630854304923914368) ec53842_1252_1_2805

@[reducible] noncomputable def ec53842_1252_1_3092 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2176066475306332514589087402000) ec53842_1252_1_2793

@[reducible] noncomputable def ec53842_1252_1_3096 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2140871539058939821703489597506278540679053312) ec53842_1252_1_2827

@[reducible] noncomputable def ec53842_1252_1_3104 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec53842_1252_1_69) :=
  ec53842_1252_1_511 ec53842_1252_1_859 ec53842_1252_1_1555

@[reducible] noncomputable def ec53842_1252_1_3106 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 21778071482940056827133360095977692463108) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21778071482940056827133360095977692463108) ec53842_1252_1_63) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 21778071482940056827133360095977692463108) ec53842_1252_1_63 ec53842_1252_1_859 ec53842_1252_1_1410

@[reducible] noncomputable def ec53842_1252_1_3107 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec53842_1252_1_62) :=
  ec53842_1252_1_539 ec53842_1252_1_923 ec53842_1252_1_1686

@[reducible] noncomputable def ec53842_1252_1_3108 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_3046

@[reducible] noncomputable def ec53842_1252_1_3109 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec53842_1252_1_69) :=
  ec53842_1252_1_1771 ec53842_1252_1_2062

@[reducible] noncomputable def ec53842_1252_1_3111 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 148) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 148) ec53842_1252_1_237) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 148) ec53842_1252_1_237 ec53842_1252_1_984 ec53842_1252_1_1514

@[reducible] noncomputable def ec53842_1252_1_3112 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 142750238123025875016552055780012) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 142750238123025875016552055780012) ec53842_1252_1_134) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 142750238123025875016552055780012) ec53842_1252_1_134 ec53842_1252_1_984 ec53842_1252_1_1365

@[reducible] noncomputable def ec53842_1252_1_3113 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_2968

@[reducible] noncomputable def ec53842_1252_1_3115 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_3025

@[reducible] noncomputable def ec53842_1252_1_3116 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_2994

@[reducible] noncomputable def ec53842_1252_1_3117 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_3034

@[reducible] noncomputable def ec53842_1252_1_3119 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2140871539058939821703489597506278540679053312) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2140871539058939821703489597506278540679053312) ec53842_1252_1_31) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2140871539058939821703489597506278540679053312) ec53842_1252_1_31 ec53842_1252_1_859 ec53842_1252_1_1646

@[reducible] noncomputable def ec53842_1252_1_3120 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_3082

@[reducible] noncomputable def ec53842_1252_1_3124 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3310089766545638466850400064921246918579400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3310089766545638466850400064921246918579400) ec53842_1252_1_226) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3310089766545638466850400064921246918579400) ec53842_1252_1_226 ec53842_1252_1_984 ec53842_1252_1_1681

@[reducible] noncomputable def ec53842_1252_1_3125 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  ec53842_1252_1_225 ec53842_1252_1_2622 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

@[reducible] noncomputable def ec53842_1252_1_3127 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_3034

@[reducible] noncomputable def ec53842_1252_1_3128 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8388872) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8388872) ec53842_1252_1_144) :=
  ec53842_1252_1_397 ec53842_1252_1_859 ec53842_1252_1_1547

@[reducible] noncomputable def ec53842_1252_1_3129 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 311537811512089657728718793760513196052) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 311537811512089657728718793760513196052) ec53842_1252_1_318) :=
  ec53842_1252_1_454 ec53842_1252_1_984 ec53842_1252_1_1462

@[reducible] noncomputable def ec53842_1252_1_3130 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 87150978765690771357622953620276300) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 87150978765690771357622953620276300) ec53842_1252_1_299) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 87150978765690771357622953620276300) ec53842_1252_1_299 ec53842_1252_1_984 ec53842_1252_1_1769

@[reducible] noncomputable def ec53842_1252_1_3131 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_3037

@[reducible] noncomputable def ec53842_1252_1_3132 :
    (ι : Type) → Fintype ι → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) :=
  fun (ι : Type) (ec_h0 : Fintype ι) ↦ ec53842_1252_1_136 (ec53842_1252_1_2667 ι ec_h0) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8))

@[reducible] noncomputable def ec53842_1252_1_3133 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5444517870734991237192767348376622333972) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5444517870734991237192767348376622333972) ec53842_1252_1_268) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5444517870734991237192767348376622333972) ec53842_1252_1_268 ec53842_1252_1_859 ec53842_1252_1_1693

@[reducible] noncomputable def ec53842_1252_1_3134 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4352132950612665029178174806400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4352132950612665029178174806400) ec53842_1252_1_306) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4352132950612665029178174806400) ec53842_1252_1_306 ec53842_1252_1_984 ec53842_1252_1_1782

@[reducible] noncomputable def ec53842_1252_1_3135 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 33849922949209616893608014800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 33849922949209616893608014800) ec53842_1252_1_205) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 33849922949209616893608014800) ec53842_1252_1_205 ec53842_1252_1_984 ec53842_1252_1_1438

@[reducible] noncomputable def ec53842_1252_1_3137 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3486039150627630854304923914368) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3486039150627630854304923914368) ec53842_1252_1_55) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3486039150627630854304923914368) ec53842_1252_1_55 ec53842_1252_1_859 ec53842_1252_1_1473

@[reducible] noncomputable def ec53842_1252_1_3138 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_3005

@[reducible] noncomputable def ec53842_1252_1_3139 :
    Nat :=
  ec53842_1252_1_117 ec53842_1252_1_2759

@[reducible] noncomputable def ec53842_1252_1_3140 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_2944

@[reducible] noncomputable def ec53842_1252_1_3141 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3600127704648171500445806374896543088) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3600127704648171500445806374896543088) ec53842_1252_1_169) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3600127704648171500445806374896543088) ec53842_1252_1_169 ec53842_1252_1_984 ec53842_1252_1_1498

@[reducible] noncomputable def ec53842_1252_1_3142 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_2994

@[reducible] noncomputable def ec53842_1252_1_3143 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_3046

@[reducible] noncomputable def ec53842_1252_1_3144 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_3082

@[reducible] noncomputable def ec53842_1252_1_3145 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3486039150627630854305293009280) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3486039150627630854305293009280) ec53842_1252_1_302) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3486039150627630854305293009280) ec53842_1252_1_302 ec53842_1252_1_859 ec53842_1252_1_1483

@[reducible] noncomputable def ec53842_1252_1_3146 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_2968

@[reducible] noncomputable def ec53842_1252_1_3147 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 872305872233851041640412622529434379904500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 872305872233851041640412622529434379904500) ec53842_1252_1_200) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 872305872233851041640412622529434379904500) ec53842_1252_1_200 ec53842_1252_1_984 ec53842_1252_1_1735

@[reducible] noncomputable def ec53842_1252_1_3148 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83888720) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83888720) ec53842_1252_1_315) :=
  ec53842_1252_1_546 ec53842_1252_1_984 ec53842_1252_1_1633

@[reducible] noncomputable def ec53842_1252_1_3149 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2369494606444673182552559486000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2369494606444673182552559486000) ec53842_1252_1_77) :=
  ec53842_1252_1_421 ec53842_1252_1_984 ec53842_1252_1_1407

@[reducible] noncomputable def ec53842_1252_1_3151 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2901421967075110019452115606000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2901421967075110019452115606000) ec53842_1252_1_316) :=
  ec53842_1252_1_475 ec53842_1252_1_984 ec53842_1252_1_1396

@[reducible] noncomputable def ec53842_1252_1_3155 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_2944

@[reducible] noncomputable def ec53842_1252_1_3156 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_3025

@[reducible] noncomputable def ec53842_1252_1_3158 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 872305872233851041640412622529441223911200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 872305872233851041640412622529441223911200) ec53842_1252_1_35) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 872305872233851041640412622529441223911200) ec53842_1252_1_35 ec53842_1252_1_984 ec53842_1252_1_1772

@[reducible] noncomputable def ec53842_1252_1_3159 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec53842_1252_1_62 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec53842_1252_1_62) :=
  ec53842_1252_1_539 ec53842_1252_1_2622

@[reducible] noncomputable def ec53842_1252_1_3161 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_3005

@[reducible] noncomputable def ec53842_1252_1_3162 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_3037

@[reducible] noncomputable def ec53842_1252_1_3164 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2535301200335566221169387691409408100) ec53842_1252_1_3025 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2535301200335566221169387691409408100) ec53842_1252_1_3025

@[reducible] noncomputable def ec53842_1252_1_3169 :
    Nat :=
  ec53842_1252_1_3162 (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_3170 :
    Nat :=
  ec53842_1252_1_3142 (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_3171 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6247538564456075083043115016763868285252403200) ec53842_1252_1_3044

@[reducible] noncomputable def ec53842_1252_1_3175 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 332124457259796103210141292332006181200) ec53842_1252_1_3057

@[reducible] noncomputable def ec53842_1252_1_3185 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2369494606444673182552559486000) ec53842_1252_1_3037 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2369494606444673182552559486000) ec53842_1252_1_3037

@[reducible] noncomputable def ec53842_1252_1_3189 :
    Nat :=
  ec53842_1252_1_2915 ec53842_1252_1_130

@[reducible] noncomputable def ec53842_1252_1_3194 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_2984

@[reducible] noncomputable def ec53842_1252_1_3196 :
    Nat :=
  ec53842_1252_1_3161 (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_3199 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4352132950612665029178174806400) ec53842_1252_1_3061

@[reducible] noncomputable def ec53842_1252_1_3203 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2140871539058939821703489597506278540679053312) ec53842_1252_1_3096

@[reducible] noncomputable def ec53842_1252_1_3206 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1426102089553479618244409426084) ec53842_1252_1_2931

@[reducible] noncomputable def ec53842_1252_1_3208 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 217780714829400616626524188132486102384640) ec53842_1252_1_2935

@[reducible] noncomputable def ec53842_1252_1_3209 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1951035452224365405039452209157621699911154500) ec53842_1252_1_3052

@[reducible] noncomputable def ec53842_1252_1_3211 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 872305872233851041640412622529434379904500) ec53842_1252_1_2995

@[reducible] noncomputable def ec53842_1252_1_3212 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83369143549551913809252967399098625141191480000) ec53842_1252_1_2991

@[reducible] noncomputable def ec53842_1252_1_3214 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 517201444892498625819050619845012173948) ec53842_1252_1_2937

@[reducible] noncomputable def ec53842_1252_1_3224 :
    Nat :=
  Nat.mul (nat_lit 18446744073709551616) ec53842_1252_1_2978

@[reducible] noncomputable def ec53842_1252_1_3229 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10128528054038388995581923219210440) ec53842_1252_1_3001

@[reducible] noncomputable def ec53842_1252_1_3235 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 653336699970331114869681998042718005170274304) ec53842_1252_1_3012

@[reducible] noncomputable def ec53842_1252_1_3239 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2176066475306332514589087402000) ec53842_1252_1_3092

@[reducible] noncomputable def ec53842_1252_1_3242 :
    Nat :=
  ec53842_1252_1_3143 (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_3243 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1267650598173055508220557280457523300) ec53842_1252_1_3070

@[reducible] noncomputable def ec53842_1252_1_3244 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3486039150627630854304923914368) ec53842_1252_1_3091

@[reducible] noncomputable def ec53842_1252_1_3250 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 49000660836615138741013749567003868790784) ec53842_1252_1_3083

@[reducible] noncomputable def ec53842_1252_1_3253 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3600127704648171500445806374896543088) ec53842_1252_1_2927

@[reducible] noncomputable def ec53842_1252_1_3254 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3310089766545638466850400064921246918579400) ec53842_1252_1_2975

@[reducible] noncomputable def ec53842_1252_1_3262 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 311537811512089657728718793760513196052) ec53842_1252_1_3027 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 311537811512089657728718793760513196052) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 311537811512089657728718793760513196052) ec53842_1252_1_3027) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 311537811512089657728718793760513196052) ec53842_1252_1_3027

@[reducible] noncomputable def ec53842_1252_1_3264 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14197686721937199277890067391448208508) ec53842_1252_1_3035

@[reducible] noncomputable def ec53842_1252_1_3265 :
    Nat :=
  ec53842_1252_1_2905 ec53842_1252_1_130

@[reducible] noncomputable def ec53842_1252_1_3268 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 311537811512089657728718793760513196052) ec53842_1252_1_3027

@[reducible] noncomputable def ec53842_1252_1_3270 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 136) ec53842_1252_1_2976

@[reducible] noncomputable def ec53842_1252_1_3274 :
    Nat :=
  ec53842_1252_1_3156 (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_3279 :
    Nat :=
  ec53842_1252_1_3120 (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_3280 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 380295175232765542011110737314156) ec53842_1252_1_3023

@[reducible] noncomputable def ec53842_1252_1_3281 :
    Nat :=
  ec53842_1252_1_2733 ec53842_1252_1_358

@[reducible] noncomputable def ec53842_1252_1_3286 :
    Nat :=
  ec53842_1252_1_2554 ec53842_1252_1_676

@[reducible] noncomputable def ec53842_1252_1_3288 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10883591223599295816002223550863929053282304) ec53842_1252_1_2996

@[reducible] noncomputable def ec53842_1252_1_3295 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 142750238123025875016552055780012) ec53842_1252_1_3006

@[reducible] noncomputable def ec53842_1252_1_3296 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 87150978765690771357622953620276300) ec53842_1252_1_3074

@[reducible] noncomputable def ec53842_1252_1_3299 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 116307449626109512305959039778160291577876) ec53842_1252_1_3071

@[reducible] noncomputable def ec53842_1252_1_3308 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5444517870734991237192767348376622333972) ec53842_1252_1_2955

@[reducible] noncomputable def ec53842_1252_1_3311 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20763508359450288047528906652204634295600) ec53842_1252_1_2950

@[reducible] noncomputable def ec53842_1252_1_3317 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 190658605344196358897279427811492541235300) ec53842_1252_1_2946

@[reducible] noncomputable def ec53842_1252_1_3323 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 126752383275035493939602143762186440) ec53842_1252_1_3059

@[reducible] noncomputable def ec53842_1252_1_3324 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 950737949639244690543631748020317560) ec53842_1252_1_2993

@[reducible] noncomputable def ec53842_1252_1_3335 :
    Nat :=
  ec53842_1252_1_3127 (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_3342 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13611192907819111256651340604668876161527200) ec53842_1252_1_2961

@[reducible] noncomputable def ec53842_1252_1_3344 :
    Nat :=
  ec53842_1252_1_2744 ec53842_1252_1_529

@[reducible] noncomputable def ec53842_1252_1_3352 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 872305872233851041640412622529441223911200) ec53842_1252_1_3058

@[reducible] noncomputable def ec53842_1252_1_3356 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 332124457259796103210141292332005772000) ec53842_1252_1_3049

@[reducible] noncomputable def ec53842_1252_1_3357 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 169249614746048084468043740) ec53842_1252_1_2965

@[reducible] noncomputable def ec53842_1252_1_3360 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2901421967075110019452115606000) ec53842_1252_1_2994 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2901421967075110019452115606000) ec53842_1252_1_2994

@[reducible] noncomputable def ec53842_1252_1_3361 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_3206

@[reducible] noncomputable def ec53842_1252_1_3366 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 13153112917407165409394687999)) ec53842_1252_1_3000

@[reducible] noncomputable def ec53842_1252_1_3367 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_3206

@[reducible] noncomputable def ec53842_1252_1_3368 :
    Nat → Nat :=
  Nat.add ec53842_1252_1_3274

@[reducible] noncomputable def ec53842_1252_1_3370 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_3199

@[reducible] noncomputable def ec53842_1252_1_3373 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) ec53842_1252_1_387 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) ec53842_1252_1_387) :=
  ec53842_1252_1_766 ec53842_1252_1_2622

@[reducible] noncomputable def ec53842_1252_1_3374 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_3199

@[reducible] noncomputable def ec53842_1252_1_3378 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20615485181679236) ec53842_1252_1_529 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20615485181679236) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20615485181679236) ec53842_1252_1_529) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20615485181679236) ec53842_1252_1_529 ec53842_1252_1_2622

@[reducible] noncomputable def ec53842_1252_1_3389 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 49000660836615138741013749567003868790784) ec53842_1252_1_3250

@[reducible] noncomputable def ec53842_1252_1_3391 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 311537811512089657728718793760513196052) ec53842_1252_1_3268

@[reducible] noncomputable def ec53842_1252_1_3394 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3486039150627630854304923914368) ec53842_1252_1_3244

@[reducible] noncomputable def ec53842_1252_1_3408 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 142750238123025875016552055780012) ec53842_1252_1_3295

@[reducible] noncomputable def ec53842_1252_1_3409 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10883591223599295816002223550863929053282304) ec53842_1252_1_3288

@[reducible] noncomputable def ec53842_1252_1_3415 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 311537811512089657728718793760513196052) ec53842_1252_1_3268 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 311537811512089657728718793760513196052) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 311537811512089657728718793760513196052) ec53842_1252_1_3268) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 311537811512089657728718793760513196052) ec53842_1252_1_3268

@[reducible] noncomputable def ec53842_1252_1_3417 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 653336699970331114869681998042718005170274304) ec53842_1252_1_3235

@[reducible] noncomputable def ec53842_1252_1_3419 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec53842_1252_1_3170

@[reducible] noncomputable def ec53842_1252_1_3422 :
    Nat :=
  ec53842_1252_1_2554 ec53842_1252_1_1130

@[reducible] noncomputable def ec53842_1252_1_3423 :
    Nat :=
  ec53842_1252_1_2736 ec53842_1252_1_807

@[reducible] noncomputable def ec53842_1252_1_3426 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 332124457259796103210141292332005772000) ec53842_1252_1_3356

@[reducible] noncomputable def ec53842_1252_1_3428 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 136) ec53842_1252_1_3270

@[reducible] noncomputable def ec53842_1252_1_3435 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20763508359450288047528906652204634295600) ec53842_1252_1_3311

@[reducible] noncomputable def ec53842_1252_1_3437 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_3194

@[reducible] noncomputable def ec53842_1252_1_3439 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10128528054038388995581923219210440) ec53842_1252_1_3229

@[reducible] noncomputable def ec53842_1252_1_3441 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1951035452224365405039452209157621699911154500) ec53842_1252_1_3209

@[reducible] noncomputable def ec53842_1252_1_3442 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 380295175232765542011110737314156) ec53842_1252_1_3280

@[reducible] noncomputable def ec53842_1252_1_3444 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 517201444892498625819050619845012173948) ec53842_1252_1_3214

@[reducible] noncomputable def ec53842_1252_1_3445 :
    Nat :=
  ec53842_1252_1_3361 (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_3446 :
    Nat :=
  ec53842_1252_1_3113 ec53842_1252_1_187

@[reducible] noncomputable def ec53842_1252_1_3451 :
    Nat :=
  ec53842_1252_1_3115 ec53842_1252_1_195

@[reducible] noncomputable def ec53842_1252_1_3454 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 872305872233851041640412622529434379904500) ec53842_1252_1_3211

@[reducible] noncomputable def ec53842_1252_1_3459 :
    Nat :=
  ec53842_1252_1_2905 ec53842_1252_1_409

@[reducible] noncomputable def ec53842_1252_1_3471 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2140871539058939821703489597506278540679053312) ec53842_1252_1_3203

@[reducible] noncomputable def ec53842_1252_1_3474 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2176066475306332514589087402000) ec53842_1252_1_3239

@[reducible] noncomputable def ec53842_1252_1_3476 :
    Nat :=
  ec53842_1252_1_3140 ec53842_1252_1_9

@[reducible] noncomputable def ec53842_1252_1_3477 :
    Nat :=
  ec53842_1252_1_3116 ec53842_1252_1_316

@[reducible] noncomputable def ec53842_1252_1_3479 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 190658605344196358897279427811492541235300) ec53842_1252_1_3317

@[reducible] noncomputable def ec53842_1252_1_3481 :
    Nat :=
  ec53842_1252_1_2565 ec53842_1252_1_1130

@[reducible] noncomputable def ec53842_1252_1_3493 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5444517870734991237192767348376622333972) ec53842_1252_1_3308

@[reducible] noncomputable def ec53842_1252_1_3495 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec53842_1252_1_3196

@[reducible] noncomputable def ec53842_1252_1_3502 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 126752383275035493939602143762186440) ec53842_1252_1_3323

@[reducible] noncomputable def ec53842_1252_1_3506 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec53842_1252_1_3344

@[reducible] noncomputable def ec53842_1252_1_3508 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13611192907819111256651340604668876161527200) ec53842_1252_1_3342

@[reducible] noncomputable def ec53842_1252_1_3509 :
    Nat :=
  ec53842_1252_1_3370 (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_3510 :
    Nat :=
  ec53842_1252_1_3374 (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_3512 :
    Nat :=
  ec53842_1252_1_3144 ec53842_1252_1_102

@[reducible] noncomputable def ec53842_1252_1_3513 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14197686721937199277890067391448208508) ec53842_1252_1_3264

@[reducible] noncomputable def ec53842_1252_1_3519 :
    Nat :=
  Nat.mul (nat_lit 1) ec53842_1252_1_3281

@[reducible] noncomputable def ec53842_1252_1_3520 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec53842_1252_1_3169

@[reducible] noncomputable def ec53842_1252_1_3522 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6247538564456075083043115016763868285252403200) ec53842_1252_1_3171

@[reducible] noncomputable def ec53842_1252_1_3523 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 116307449626109512305959039778160291577876) ec53842_1252_1_3299

@[reducible] noncomputable def ec53842_1252_1_3525 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 169249614746048084468043740) ec53842_1252_1_3357

@[reducible] noncomputable def ec53842_1252_1_3526 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3600127704648171500445806374896543088) ec53842_1252_1_3253

@[reducible] noncomputable def ec53842_1252_1_3528 :
    Nat :=
  ec53842_1252_1_3155 ec53842_1252_1_9

@[reducible] noncomputable def ec53842_1252_1_3529 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 332124457259796103210141292332006181200) ec53842_1252_1_3175

@[reducible] noncomputable def ec53842_1252_1_3532 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 872305872233851041640412622529441223911200) ec53842_1252_1_3352

@[reducible] noncomputable def ec53842_1252_1_3533 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 87150978765690771357622953620276300) ec53842_1252_1_3296

@[reducible] noncomputable def ec53842_1252_1_3534 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1267650598173055508220557280457523300) ec53842_1252_1_3243

@[reducible] noncomputable def ec53842_1252_1_3535 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83369143549551913809252967399098625141191480000) ec53842_1252_1_3212

@[reducible] noncomputable def ec53842_1252_1_3541 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3310089766545638466850400064921246918579400) ec53842_1252_1_3254

@[reducible] noncomputable def ec53842_1252_1_3542 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 950737949639244690543631748020317560) ec53842_1252_1_3324

@[reducible] noncomputable def ec53842_1252_1_3547 :
    Nat :=
  ec53842_1252_1_3108 ec53842_1252_1_322

@[reducible] noncomputable def ec53842_1252_1_3548 :
    Nat :=
  Nat.mul (nat_lit 18446744073709551616) ec53842_1252_1_3335

@[reducible] noncomputable def ec53842_1252_1_3552 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 217780714829400616626524188132486102384640) ec53842_1252_1_3208

@[reducible] noncomputable def ec53842_1252_1_3571 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_3474

@[reducible] noncomputable def ec53842_1252_1_3573 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_3474

@[reducible] noncomputable def ec53842_1252_1_3575 :
    Nat → Nat :=
  Nat.add ec53842_1252_1_3477

@[reducible] noncomputable def ec53842_1252_1_3590 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec53842_1252_1_519 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec53842_1252_1_519) :=
  ec53842_1252_1_684 ec53842_1252_1_2752

@[reducible] noncomputable def ec53842_1252_1_3595 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 11968365614184828830239969700) ec53842_1252_1_473 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 11968365614184828830239969700) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11968365614184828830239969700) ec53842_1252_1_473) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 11968365614184828830239969700) ec53842_1252_1_473 ec53842_1252_1_2813

@[reducible] noncomputable def ec53842_1252_1_3599 :
    Nat :=
  Nat.mul (nat_lit 70) ec53842_1252_1_3512

@[reducible] noncomputable def ec53842_1252_1_3601 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 49000660836615138741013749567003868790784) ec53842_1252_1_3389

@[reducible] noncomputable def ec53842_1252_1_3602 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec53842_1252_1_3476

@[reducible] noncomputable def ec53842_1252_1_3605 :
    Nat :=
  ec53842_1252_1_3571 (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_3618 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 653336699970331114869681998042718005170274304) ec53842_1252_1_3417

@[reducible] noncomputable def ec53842_1252_1_3620 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3310089766545638466850400064921246918579400) ec53842_1252_1_3541

@[reducible] noncomputable def ec53842_1252_1_3621 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6247538564456075083043115016763868285252403200) ec53842_1252_1_3522

@[reducible] noncomputable def ec53842_1252_1_3622 :
    Nat :=
  Nat.add (nat_lit 0) ec53842_1252_1_3445

@[reducible] noncomputable def ec53842_1252_1_3627 :
    Nat :=
  ec53842_1252_1_3374 ec53842_1252_1_306

@[reducible] noncomputable def ec53842_1252_1_3628 :
    Nat :=
  ec53842_1252_1_2744 ec53842_1252_1_1213

@[reducible] noncomputable def ec53842_1252_1_3631 :
    (ι : Type) → Fintype ι → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (ι : Type) (ec_h0 : Fintype ι) ↦ ec53842_1252_1_646 (ec53842_1252_1_2913 ι ec_h0)

@[reducible] noncomputable def ec53842_1252_1_3632 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 872305872233851041640412622529441223911200) ec53842_1252_1_3532

@[reducible] noncomputable def ec53842_1252_1_3634 :
    Nat :=
  ec53842_1252_1_2565 ec53842_1252_1_1574

@[reducible] noncomputable def ec53842_1252_1_3635 :
    Nat :=
  ec53842_1252_1_2746 ec53842_1252_1_1197

@[reducible] noncomputable def ec53842_1252_1_3636 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2140871539058939821703489597506278540679053312) ec53842_1252_1_3471

@[reducible] noncomputable def ec53842_1252_1_3638 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec53842_1252_1_3509

@[reducible] noncomputable def ec53842_1252_1_3639 :
    Nat :=
  ec53842_1252_1_3162 ec53842_1252_1_416

@[reducible] noncomputable def ec53842_1252_1_3644 :
    Nat :=
  ec53842_1252_1_2353 ec53842_1252_1_2004

@[reducible] noncomputable def ec53842_1252_1_3646 :
    Nat :=
  ec53842_1252_1_3142 ec53842_1252_1_554

@[reducible] noncomputable def ec53842_1252_1_3647 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20763508359450288047528906652204634295600) ec53842_1252_1_3435

@[reducible] noncomputable def ec53842_1252_1_3649 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 517201444892498625819050619845012173948) ec53842_1252_1_3444

@[reducible] noncomputable def ec53842_1252_1_3650 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 136) ec53842_1252_1_3428

@[reducible] noncomputable def ec53842_1252_1_3651 :
    Nat :=
  ec53842_1252_1_3573 (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_3653 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 190658605344196358897279427811492541235300) ec53842_1252_1_3479

@[reducible] noncomputable def ec53842_1252_1_3657 :
    Nat :=
  ec53842_1252_1_3120 ec53842_1252_1_521

@[reducible] noncomputable def ec53842_1252_1_3659 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1267650598173055508220557280457523300) ec53842_1252_1_3534

@[reducible] noncomputable def ec53842_1252_1_3661 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10128528054038388995581923219210440) ec53842_1252_1_3439

@[reducible] noncomputable def ec53842_1252_1_3662 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 332124457259796103210141292332006181200) ec53842_1252_1_3529

@[reducible] noncomputable def ec53842_1252_1_3664 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3486039150627630854304923914368) ec53842_1252_1_3394

@[reducible] noncomputable def ec53842_1252_1_3666 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3600127704648171500445806374896543088) ec53842_1252_1_3526

@[reducible] noncomputable def ec53842_1252_1_3671 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 872305872233851041640412622529434379904500) ec53842_1252_1_3454

@[reducible] noncomputable def ec53842_1252_1_3672 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10883591223599295816002223550863929053282304) ec53842_1252_1_3409

@[reducible] noncomputable def ec53842_1252_1_3674 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 126752383275035493939602143762186440) ec53842_1252_1_3502

@[reducible] noncomputable def ec53842_1252_1_3679 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83369143549551913809252967399098625141191480000) ec53842_1252_1_3535

@[reducible] noncomputable def ec53842_1252_1_3683 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13611192907819111256651340604668876161527200) ec53842_1252_1_3508

@[reducible] noncomputable def ec53842_1252_1_3686 :
    Nat :=
  Nat.mul (nat_lit 70) ec53842_1252_1_3547

@[reducible] noncomputable def ec53842_1252_1_3688 :
    Nat :=
  ec53842_1252_1_3361 ec53842_1252_1_266

@[reducible] noncomputable def ec53842_1252_1_3689 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 332124457259796103210141292332005772000) ec53842_1252_1_3426

@[reducible] noncomputable def ec53842_1252_1_3695 :
    Nat :=
  Nat.mul (nat_lit 18446744073709551616) ec53842_1252_1_3510

@[reducible] noncomputable def ec53842_1252_1_3701 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 217780714829400616626524188132486102384640) ec53842_1252_1_3552

@[reducible] noncomputable def ec53842_1252_1_3705 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 116307449626109512305959039778160291577876) ec53842_1252_1_3523

@[reducible] noncomputable def ec53842_1252_1_3708 :
    Nat :=
  ec53842_1252_1_3113 ec53842_1252_1_385

@[reducible] noncomputable def ec53842_1252_1_3710 :
    Nat :=
  ec53842_1252_1_3143 ec53842_1252_1_501

@[reducible] noncomputable def ec53842_1252_1_3711 :
    Nat :=
  Nat.add (nat_lit 0) ec53842_1252_1_3476

@[reducible] noncomputable def ec53842_1252_1_3714 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14197686721937199277890067391448208508) ec53842_1252_1_3513

@[reducible] noncomputable def ec53842_1252_1_3715 :
    Nat :=
  ec53842_1252_1_2554 ec53842_1252_1_1574

@[reducible] noncomputable def ec53842_1252_1_3717 :
    Nat :=
  ec53842_1252_1_3146 ec53842_1252_1_385

@[reducible] noncomputable def ec53842_1252_1_3718 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5444517870734991237192767348376622333972) ec53842_1252_1_3493

@[reducible] noncomputable def ec53842_1252_1_3719 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 950737949639244690543631748020317560) ec53842_1252_1_3542

@[reducible] noncomputable def ec53842_1252_1_3724 :
    Nat :=
  Nat.mul (nat_lit 18446744073709551616) ec53842_1252_1_3528

@[reducible] noncomputable def ec53842_1252_1_3726 :
    Nat :=
  Nat.mul (nat_lit 70) ec53842_1252_1_3451

@[reducible] noncomputable def ec53842_1252_1_3729 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 87150978765690771357622953620276300) ec53842_1252_1_3533

@[reducible] noncomputable def ec53842_1252_1_3731 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 311537811512089657728718793760513196052) ec53842_1252_1_3391

@[reducible] noncomputable def ec53842_1252_1_3733 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 380295175232765542011110737314156) ec53842_1252_1_3442

@[reducible] noncomputable def ec53842_1252_1_3735 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 142750238123025875016552055780012) ec53842_1252_1_3408

@[reducible] noncomputable def ec53842_1252_1_3745 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 169249614746048084468043740) ec53842_1252_1_3525

@[reducible] noncomputable def ec53842_1252_1_3747 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 311537811512089657728718793760513196052) ec53842_1252_1_3391 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 311537811512089657728718793760513196052) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 311537811512089657728718793760513196052) ec53842_1252_1_3391) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 311537811512089657728718793760513196052) ec53842_1252_1_3391

@[reducible] noncomputable def ec53842_1252_1_3748 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_3437

@[reducible] noncomputable def ec53842_1252_1_3749 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec53842_1252_1_3445

@[reducible] noncomputable def ec53842_1252_1_3752 :
    Nat :=
  ec53842_1252_1_2358 ec53842_1252_1_2004

@[reducible] noncomputable def ec53842_1252_1_3758 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1951035452224365405039452209157621699911154500) ec53842_1252_1_3441

@[reducible] noncomputable def ec53842_1252_1_3762 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83888720) ec53842_1252_1_715 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83888720) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83888720) ec53842_1252_1_715) :=
  ec53842_1252_1_1003 ec53842_1252_1_2813

@[reducible] noncomputable def ec53842_1252_1_3764 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 120892581961462917480172400) ec53842_1252_1_824 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 120892581961462917480172400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 120892581961462917480172400) ec53842_1252_1_824) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 120892581961462917480172400) ec53842_1252_1_824 ec53842_1252_1_2813

@[reducible] noncomputable def ec53842_1252_1_3765 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2369494606444673182552559486000) ec53842_1252_1_834 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2369494606444673182552559486000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2369494606444673182552559486000) ec53842_1252_1_834) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2369494606444673182552559486000) ec53842_1252_1_834 ec53842_1252_1_2813

@[reducible] noncomputable def ec53842_1252_1_3767 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2535301200335566221169387691409408100) ec53842_1252_1_810 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2535301200335566221169387691409408100) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2535301200335566221169387691409408100) ec53842_1252_1_810) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2535301200335566221169387691409408100) ec53842_1252_1_810 ec53842_1252_1_2813

@[reducible] noncomputable def ec53842_1252_1_3768 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) ec53842_1252_1_647 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec53842_1252_1_647) :=
  ec53842_1252_1_1143 ec53842_1252_1_2752

@[reducible] noncomputable def ec53842_1252_1_3770 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2901421967075110019452115606000) ec53842_1252_1_768 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2901421967075110019452115606000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2901421967075110019452115606000) ec53842_1252_1_768) :=
  ec53842_1252_1_1306 ec53842_1252_1_2813

@[reducible] noncomputable def ec53842_1252_1_3802 :
    Nat :=
  Nat.mul (nat_lit 18446744073709551616) ec53842_1252_1_3717

@[reducible] noncomputable def ec53842_1252_1_3803 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 87150978765690771357622953620276300) ec53842_1252_1_3729

@[reducible] noncomputable def ec53842_1252_1_3805 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1267650598173055508220557280457523300) ec53842_1252_1_3659

@[reducible] noncomputable def ec53842_1252_1_3807 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 142750238123025875016552055780012) ec53842_1252_1_3735

@[reducible] noncomputable def ec53842_1252_1_3809 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 872305872233851041640412622529441223911200) ec53842_1252_1_3632

@[reducible] noncomputable def ec53842_1252_1_3815 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5444517870734991237192767348376622333972) ec53842_1252_1_3718

@[reducible] noncomputable def ec53842_1252_1_3818 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3912) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3912) ec53842_1252_1_476) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3912) ec53842_1252_1_476 ec53842_1252_1_329 ec53842_1252_1_2734

@[reducible] noncomputable def ec53842_1252_1_3820 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 116307449626109512305959039778160291577876) ec53842_1252_1_3705

@[reducible] noncomputable def ec53842_1252_1_3821 :
    Nat :=
  ec53842_1252_1_2565 ec53842_1252_1_1881

@[reducible] noncomputable def ec53842_1252_1_3822 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 332124457259796103210141292332005772000) ec53842_1252_1_3689

@[reducible] noncomputable def ec53842_1252_1_3823 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 136) ec53842_1252_1_3650

@[reducible] noncomputable def ec53842_1252_1_3824 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3310089766545638466850400064921246918579400) ec53842_1252_1_3620

@[reducible] noncomputable def ec53842_1252_1_3834 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10128528054038388995581923219210440) ec53842_1252_1_3661

@[reducible] noncomputable def ec53842_1252_1_3835 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 311537811512089657728718793760513196052) ec53842_1252_1_3731

@[reducible] noncomputable def ec53842_1252_1_3836 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2140871539058939821703489597506278540679053312) ec53842_1252_1_3636

@[reducible] noncomputable def ec53842_1252_1_3837 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 380295175232765542011110737314156) ec53842_1252_1_3733

@[reducible] noncomputable def ec53842_1252_1_3847 :
    Nat :=
  Nat.mul (nat_lit 18446744073709551616) ec53842_1252_1_3651

@[reducible] noncomputable def ec53842_1252_1_3854 :
    Nat :=
  ec53842_1252_1_2733 ec53842_1252_1_1534

@[reducible] noncomputable def ec53842_1252_1_3855 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 126752383275035493939602143762186440) ec53842_1252_1_3674

@[reducible] noncomputable def ec53842_1252_1_3857 :
    Nat :=
  ec53842_1252_1_3108 ec53842_1252_1_798

@[reducible] noncomputable def ec53842_1252_1_3859 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) ec53842_1252_1_85) :=
  ec53842_1252_1_435 ec53842_1252_1_2167 ec53842_1252_1_1697

@[reducible] noncomputable def ec53842_1252_1_3861 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 950737949639244690543631748020317560) ec53842_1252_1_3719

@[reducible] noncomputable def ec53842_1252_1_3865 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14197686721937199277890067391448208508) ec53842_1252_1_3714

@[reducible] noncomputable def ec53842_1252_1_3868 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec53842_1252_1_3708

@[reducible] noncomputable def ec53842_1252_1_3871 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 653336699970331114869681998042718005170274304) ec53842_1252_1_3618

@[reducible] noncomputable def ec53842_1252_1_3872 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_3748

@[reducible] noncomputable def ec53842_1252_1_3879 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 872305872233851041640412622529434379904500) ec53842_1252_1_3671

@[reducible] noncomputable def ec53842_1252_1_3880 :
    Nat :=
  Nat.mul (nat_lit 70) ec53842_1252_1_3605

@[reducible] noncomputable def ec53842_1252_1_3881 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3236) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3236) ec53842_1252_1_392) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3236) ec53842_1252_1_392 ec53842_1252_1_335 ec53842_1252_1_2730

@[reducible] noncomputable def ec53842_1252_1_3886 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 26296400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26296400) ec53842_1252_1_396) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 26296400) ec53842_1252_1_396 ec53842_1252_1_327 ec53842_1252_1_2741

@[reducible] noncomputable def ec53842_1252_1_3888 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3486039150627630854304923914368) ec53842_1252_1_3664

@[reducible] noncomputable def ec53842_1252_1_3892 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 217780714829400616626524188132486102384640) ec53842_1252_1_3701

@[reducible] noncomputable def ec53842_1252_1_3893 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 517201444892498625819050619845012173948) ec53842_1252_1_3649

@[reducible] noncomputable def ec53842_1252_1_3894 :
    Nat :=
  ec53842_1252_1_2744 ec53842_1252_1_1417

@[reducible] noncomputable def ec53842_1252_1_3895 :
    Nat :=
  Nat.add (nat_lit 0) ec53842_1252_1_3605

@[reducible] noncomputable def ec53842_1252_1_3896 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83369143549551913809252967399098625141191480000) ec53842_1252_1_3679

@[reducible] noncomputable def ec53842_1252_1_3898 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 190658605344196358897279427811492541235300) ec53842_1252_1_3653

@[reducible] noncomputable def ec53842_1252_1_3900 :
    Nat :=
  ec53842_1252_1_3156 ec53842_1252_1_810

@[reducible] noncomputable def ec53842_1252_1_3901 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13611192907819111256651340604668876161527200) ec53842_1252_1_3683

@[reducible] noncomputable def ec53842_1252_1_3909 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6247538564456075083043115016763868285252403200) ec53842_1252_1_3621

@[reducible] noncomputable def ec53842_1252_1_3910 :
    Nat :=
  ec53842_1252_1_3144 ec53842_1252_1_722

@[reducible] noncomputable def ec53842_1252_1_3912 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 317544) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 317544) ec53842_1252_1_399) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 317544) ec53842_1252_1_399 ec53842_1252_1_328 ec53842_1252_1_2745

@[reducible] noncomputable def ec53842_1252_1_3913 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 49000660836615138741013749567003868790784) ec53842_1252_1_3601

@[reducible] noncomputable def ec53842_1252_1_3915 :
    Nat :=
  Nat.mul (nat_lit 100) ec53842_1252_1_3657

@[reducible] noncomputable def ec53842_1252_1_3919 :
    Nat :=
  Nat.mul (nat_lit 100) ec53842_1252_1_3710

@[reducible] noncomputable def ec53842_1252_1_3921 :
    Nat :=
  ec53842_1252_1_3361 ec53842_1252_1_469

@[reducible] noncomputable def ec53842_1252_1_3922 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3600127704648171500445806374896543088) ec53842_1252_1_3666

@[reducible] noncomputable def ec53842_1252_1_3928 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 311537811512089657728718793760513196052) ec53842_1252_1_3731 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 311537811512089657728718793760513196052) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 311537811512089657728718793760513196052) ec53842_1252_1_3731) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 311537811512089657728718793760513196052) ec53842_1252_1_3731

@[reducible] noncomputable def ec53842_1252_1_3934 :
    Nat :=
  ec53842_1252_1_3140 ec53842_1252_1_828

@[reducible] noncomputable def ec53842_1252_1_3943 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 332124457259796103210141292332006181200) ec53842_1252_1_3662

@[reducible] noncomputable def ec53842_1252_1_3945 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 169249614746048084468043740) ec53842_1252_1_3745

@[reducible] noncomputable def ec53842_1252_1_3946 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20763508359450288047528906652204634295600) ec53842_1252_1_3647

@[reducible] noncomputable def ec53842_1252_1_3947 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1951035452224365405039452209157621699911154500) ec53842_1252_1_3758

@[reducible] noncomputable def ec53842_1252_1_3950 :
    Nat :=
  Nat.add (nat_lit 0) ec53842_1252_1_3646

@[reducible] noncomputable def ec53842_1252_1_3955 :
    Nat :=
  ec53842_1252_1_3573 ec53842_1252_1_203

@[reducible] noncomputable def ec53842_1252_1_3956 :
    Nat :=
  ec53842_1252_1_2554 ec53842_1252_1_1881

@[reducible] noncomputable def ec53842_1252_1_3960 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10883591223599295816002223550863929053282304) ec53842_1252_1_3672

@[reducible] noncomputable def ec53842_1252_1_3962 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_3805

@[reducible] noncomputable def ec53842_1252_1_3963 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 356525522388369904232531230719)) ec53842_1252_1_3622

@[reducible] noncomputable def ec53842_1252_1_3968 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_3805

@[reducible] noncomputable def ec53842_1252_1_3980 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 1317729143379945799286783999789)) ec53842_1252_1_3711

@[reducible] noncomputable def ec53842_1252_1_3994 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 126752383275035493939602143762186440) ec53842_1252_1_3855

@[reducible] noncomputable def ec53842_1252_1_4000 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 190658605344196358897279427811492541235300) ec53842_1252_1_3898

@[reducible] noncomputable def ec53842_1252_1_4005 :
    (ι : Type) → Fintype ι → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec53842_1252_1_62) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C : Nat) ↦ ec53842_1252_1_1538 ι ec_h0 (ec53842_1252_1_2911 ι ec_h0 C)

@[reducible] noncomputable def ec53842_1252_1_4006 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83369143549551913809252967399098625141191480000) ec53842_1252_1_3896

@[reducible] noncomputable def ec53842_1252_1_4009 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 87150978765690771357622953620276300) ec53842_1252_1_3803

@[reducible] noncomputable def ec53842_1252_1_4010 :
    Nat :=
  ec53842_1252_1_3146 ec53842_1252_1_1039

@[reducible] noncomputable def ec53842_1252_1_4012 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 142750238123025875016552055780012) ec53842_1252_1_3807

@[reducible] noncomputable def ec53842_1252_1_4014 :
    Nat :=
  Nat.mul (nat_lit 65536) ec53842_1252_1_3821

@[reducible] noncomputable def ec53842_1252_1_4016 :
    Nat :=
  ec53842_1252_1_3370 ec53842_1252_1_732

@[reducible] noncomputable def ec53842_1252_1_4017 :
    Nat :=
  ec53842_1252_1_3144 ec53842_1252_1_1228

@[reducible] noncomputable def ec53842_1252_1_4018 :
    Nat :=
  ec53842_1252_1_2905 ec53842_1252_1_1607

@[reducible] noncomputable def ec53842_1252_1_4019 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6247538564456075083043115016763868285252403200) ec53842_1252_1_3909

@[reducible] noncomputable def ec53842_1252_1_4020 :
    Nat :=
  Nat.mul (nat_lit 100) ec53842_1252_1_3900

@[reducible] noncomputable def ec53842_1252_1_4027 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 49000660836615138741013749567003868790784) ec53842_1252_1_3913

@[reducible] noncomputable def ec53842_1252_1_4030 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 517201444892498625819050619845012173948) ec53842_1252_1_3893

@[reducible] noncomputable def ec53842_1252_1_4031 :
    Nat :=
  ec53842_1252_1_3968 (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_4032 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 950737949639244690543631748020317560) ec53842_1252_1_3861

@[reducible] noncomputable def ec53842_1252_1_4034 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 116307449626109512305959039778160291577876) ec53842_1252_1_3820

@[reducible] noncomputable def ec53842_1252_1_4035 :
    Nat :=
  ec53842_1252_1_3140 ec53842_1252_1_1278

@[reducible] noncomputable def ec53842_1252_1_4036 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 311537811512089657728718793760513196052) ec53842_1252_1_3835

@[reducible] noncomputable def ec53842_1252_1_4037 :
    Nat :=
  ec53842_1252_1_3155 ec53842_1252_1_1278

@[reducible] noncomputable def ec53842_1252_1_4038 :
    Nat :=
  ec53842_1252_1_3115 ec53842_1252_1_1125

@[reducible] noncomputable def ec53842_1252_1_4044 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 311537811512089657728718793760513196052) ec53842_1252_1_3835 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 311537811512089657728718793760513196052) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 311537811512089657728718793760513196052) ec53842_1252_1_3835) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 311537811512089657728718793760513196052) ec53842_1252_1_3835

@[reducible] noncomputable def ec53842_1252_1_4048 :
    Nat :=
  ec53842_1252_1_3143 ec53842_1252_1_1287

@[reducible] noncomputable def ec53842_1252_1_4049 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10128528054038388995581923219210440) ec53842_1252_1_3834

@[reducible] noncomputable def ec53842_1252_1_4054 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 332124457259796103210141292332006181200) ec53842_1252_1_3943

@[reducible] noncomputable def ec53842_1252_1_4058 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 380295175232765542011110737314156) ec53842_1252_1_3837

@[reducible] noncomputable def ec53842_1252_1_4059 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 872305872233851041640412622529441223911200) ec53842_1252_1_3809

@[reducible] noncomputable def ec53842_1252_1_4065 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14197686721937199277890067391448208508) ec53842_1252_1_3865

@[reducible] noncomputable def ec53842_1252_1_4072 :
    Nat :=
  ec53842_1252_1_2565 ec53842_1252_1_2233

@[reducible] noncomputable def ec53842_1252_1_4075 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 653336699970331114869681998042718005170274304) ec53842_1252_1_3871

@[reducible] noncomputable def ec53842_1252_1_4079 :
    Nat :=
  Nat.mul (nat_lit 100) ec53842_1252_1_3955

@[reducible] noncomputable def ec53842_1252_1_4081 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 136) ec53842_1252_1_3823

@[reducible] noncomputable def ec53842_1252_1_4082 :
    Nat :=
  ec53842_1252_1_3120 ec53842_1252_1_1228

@[reducible] noncomputable def ec53842_1252_1_4083 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3310089766545638466850400064921246918579400) ec53842_1252_1_3824

@[reducible] noncomputable def ec53842_1252_1_4087 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5444517870734991237192767348376622333972) ec53842_1252_1_3815

@[reducible] noncomputable def ec53842_1252_1_4090 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 332124457259796103210141292332005772000) ec53842_1252_1_3822

@[reducible] noncomputable def ec53842_1252_1_4091 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_3872

@[reducible] noncomputable def ec53842_1252_1_4093 :
    Nat :=
  ec53842_1252_1_3108 ec53842_1252_1_1287

@[reducible] noncomputable def ec53842_1252_1_4094 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3600127704648171500445806374896543088) ec53842_1252_1_3922

@[reducible] noncomputable def ec53842_1252_1_4099 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1951035452224365405039452209157621699911154500) ec53842_1252_1_3947

@[reducible] noncomputable def ec53842_1252_1_4104 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20763508359450288047528906652204634295600) ec53842_1252_1_3946

@[reducible] noncomputable def ec53842_1252_1_4108 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10883591223599295816002223550863929053282304) ec53842_1252_1_3960

@[reducible] noncomputable def ec53842_1252_1_4111 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13611192907819111256651340604668876161527200) ec53842_1252_1_3901

@[reducible] noncomputable def ec53842_1252_1_4112 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2140871539058939821703489597506278540679053312) ec53842_1252_1_3836

@[reducible] noncomputable def ec53842_1252_1_4113 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3486039150627630854304923914368) ec53842_1252_1_3888

@[reducible] noncomputable def ec53842_1252_1_4117 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 872305872233851041640412622529434379904500) ec53842_1252_1_3879

@[reducible] noncomputable def ec53842_1252_1_4123 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 169249614746048084468043740) ec53842_1252_1_3945

@[reducible] noncomputable def ec53842_1252_1_4137 :
    Nat :=
  ec53842_1252_1_3361 ec53842_1252_1_847

@[reducible] noncomputable def ec53842_1252_1_4138 :
    Nat :=
  ec53842_1252_1_3156 ec53842_1252_1_1125

@[reducible] noncomputable def ec53842_1252_1_4142 :
    Nat :=
  ec53842_1252_1_2554 ec53842_1252_1_2233

@[reducible] noncomputable def ec53842_1252_1_4150 :
    Nat → Nat :=
  Nat.add ec53842_1252_1_4020

@[reducible] noncomputable def ec53842_1252_1_4158 :
    Nat :=
  ec53842_1252_1_104 ec53842_1252_1_3950

@[reducible] noncomputable def ec53842_1252_1_4164 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_4058

@[reducible] noncomputable def ec53842_1252_1_4168 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_4058

@[reducible] noncomputable def ec53842_1252_1_4170 :
    Nat :=
  ec53842_1252_1_280 ec53842_1252_1_3895

@[reducible] noncomputable def ec53842_1252_1_4181 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 517201444892498625819050619845012173948) ec53842_1252_1_4030

@[reducible] noncomputable def ec53842_1252_1_4182 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 872305872233851041640412622529441223911200) ec53842_1252_1_4059

@[reducible] noncomputable def ec53842_1252_1_4188 :
    Nat :=
  ec53842_1252_1_3370 ec53842_1252_1_1121

@[reducible] noncomputable def ec53842_1252_1_4189 :
    Nat :=
  ec53842_1252_1_3115 ec53842_1252_1_1406

@[reducible] noncomputable def ec53842_1252_1_4198 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 136) ec53842_1252_1_4081

@[reducible] noncomputable def ec53842_1252_1_4199 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3600127704648171500445806374896543088) ec53842_1252_1_4094

@[reducible] noncomputable def ec53842_1252_1_4200 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 142750238123025875016552055780012) ec53842_1252_1_4012

@[reducible] noncomputable def ec53842_1252_1_4205 :
    (ι : Type) → Fintype ι → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) ec53842_1252_1_120) :=
  fun (ι : Type) (ec_h0 : Fintype ι) ↦ ec53842_1252_1_1724 ι ec_h0 (ec53842_1252_1_3132 ι ec_h0)

@[reducible] noncomputable def ec53842_1252_1_4215 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec53842_1252_1_69) :=
  ec53842_1252_1_511 ec53842_1252_1_2622 ec53842_1252_1_1555

@[reducible] noncomputable def ec53842_1252_1_4218 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 116307449626109512305959039778160291577876) ec53842_1252_1_4034

@[reducible] noncomputable def ec53842_1252_1_4223 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 950737949639244690543631748020317560) ec53842_1252_1_4032

@[reducible] noncomputable def ec53842_1252_1_4226 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 49000660836615138741013749567003868790784) ec53842_1252_1_4027

@[reducible] noncomputable def ec53842_1252_1_4227 :
    Nat :=
  ec53842_1252_1_3573 ec53842_1252_1_779

@[reducible] noncomputable def ec53842_1252_1_4231 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13611192907819111256651340604668876161527200) ec53842_1252_1_4111

@[reducible] noncomputable def ec53842_1252_1_4232 :
    Nat :=
  ec53842_1252_1_3962 ec53842_1252_1_126

@[reducible] noncomputable def ec53842_1252_1_4233 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_4091

@[reducible] noncomputable def ec53842_1252_1_4234 :
    Nat :=
  ec53842_1252_1_3113 ec53842_1252_1_1541

@[reducible] noncomputable def ec53842_1252_1_4237 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 126752383275035493939602143762186440) ec53842_1252_1_3994

@[reducible] noncomputable def ec53842_1252_1_4243 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6247538564456075083043115016763868285252403200) ec53842_1252_1_4019

@[reducible] noncomputable def ec53842_1252_1_4245 :
    Nat :=
  Nat.mul (nat_lit 30000) ec53842_1252_1_4138

@[reducible] noncomputable def ec53842_1252_1_4250 :
    Nat :=
  Nat.mul (nat_lit 70) ec53842_1252_1_4031

@[reducible] noncomputable def ec53842_1252_1_4251 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3486039150627630854304923914368) ec53842_1252_1_4113

@[reducible] noncomputable def ec53842_1252_1_4260 :
    Nat :=
  Nat.mul (nat_lit 30000) ec53842_1252_1_4082

@[reducible] noncomputable def ec53842_1252_1_4261 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14197686721937199277890067391448208508) ec53842_1252_1_4065

@[reducible] noncomputable def ec53842_1252_1_4262 :
    Nat :=
  Nat.add (nat_lit 0) ec53842_1252_1_4035

@[reducible] noncomputable def ec53842_1252_1_4266 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 332124457259796103210141292332006181200) ec53842_1252_1_4054

@[reducible] noncomputable def ec53842_1252_1_4267 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 311537811512089657728718793760513196052) ec53842_1252_1_4036 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 311537811512089657728718793760513196052) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 311537811512089657728718793760513196052) ec53842_1252_1_4036) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 311537811512089657728718793760513196052) ec53842_1252_1_4036

@[reducible] noncomputable def ec53842_1252_1_4268 :
    Nat :=
  Nat.mul (nat_lit 10000) ec53842_1252_1_4093

@[reducible] noncomputable def ec53842_1252_1_4270 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 87150978765690771357622953620276300) ec53842_1252_1_4009

@[reducible] noncomputable def ec53842_1252_1_4272 :
    Nat :=
  ec53842_1252_1_3140 ec53842_1252_1_1457

@[reducible] noncomputable def ec53842_1252_1_4273 :
    Nat :=
  Nat.add (nat_lit 0) ec53842_1252_1_4031

@[reducible] noncomputable def ec53842_1252_1_4274 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 169249614746048084468043740) ec53842_1252_1_4123

@[reducible] noncomputable def ec53842_1252_1_4276 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 311537811512089657728718793760513196052) ec53842_1252_1_4036

@[reducible] noncomputable def ec53842_1252_1_4280 :
    Nat :=
  Nat.mul (nat_lit 10000) ec53842_1252_1_4038

@[reducible] noncomputable def ec53842_1252_1_4282 :
    Nat :=
  Nat.mul (nat_lit 30000) ec53842_1252_1_4048

@[reducible] noncomputable def ec53842_1252_1_4285 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 872305872233851041640412622529434379904500) ec53842_1252_1_4117

@[reducible] noncomputable def ec53842_1252_1_4290 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 653336699970331114869681998042718005170274304) ec53842_1252_1_4075

@[reducible] noncomputable def ec53842_1252_1_4291 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 190658605344196358897279427811492541235300) ec53842_1252_1_4000

@[reducible] noncomputable def ec53842_1252_1_4292 :
    Nat :=
  ec53842_1252_1_4168 (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_4293 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1951035452224365405039452209157621699911154500) ec53842_1252_1_4099

@[reducible] noncomputable def ec53842_1252_1_4294 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2140871539058939821703489597506278540679053312) ec53842_1252_1_4112

@[reducible] noncomputable def ec53842_1252_1_4295 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5444517870734991237192767348376622333972) ec53842_1252_1_4087

@[reducible] noncomputable def ec53842_1252_1_4298 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10883591223599295816002223550863929053282304) ec53842_1252_1_4108

@[reducible] noncomputable def ec53842_1252_1_4299 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12582916) ec53842_1252_1_30) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12582916) ec53842_1252_1_30 ec53842_1252_1_2622 ec53842_1252_1_1371

@[reducible] noncomputable def ec53842_1252_1_4301 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20763508359450288047528906652204634295600) ec53842_1252_1_4104

@[reducible] noncomputable def ec53842_1252_1_4302 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10128528054038388995581923219210440) ec53842_1252_1_4049

@[reducible] noncomputable def ec53842_1252_1_4305 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 332124457259796103210141292332005772000) ec53842_1252_1_4090

@[reducible] noncomputable def ec53842_1252_1_4306 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3310089766545638466850400064921246918579400) ec53842_1252_1_4083

@[reducible] noncomputable def ec53842_1252_1_4307 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) ec53842_1252_1_150) :=
  ec53842_1252_1_509 ec53842_1252_1_2622 ec53842_1252_1_1392

@[reducible] noncomputable def ec53842_1252_1_4309 :
    Nat :=
  Nat.mul (nat_lit 10000) ec53842_1252_1_4017

@[reducible] noncomputable def ec53842_1252_1_4316 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83369143549551913809252967399098625141191480000) ec53842_1252_1_4006

@[reducible] noncomputable def ec53842_1252_1_4321 :
    Nat :=
  ec53842_1252_1_3571 ec53842_1252_1_779

@[reducible] noncomputable def ec53842_1252_1_4322 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec53842_1252_1_62) :=
  ec53842_1252_1_3159 ec53842_1252_1_1686

@[reducible] noncomputable def ec53842_1252_1_4323 :
    Nat :=
  ec53842_1252_1_2736 ec53842_1252_1_2202

@[reducible] noncomputable def ec53842_1252_1_4325 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_4274

@[reducible] noncomputable def ec53842_1252_1_4326 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_4198

@[reducible] noncomputable def ec53842_1252_1_4329 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_4274

@[reducible] noncomputable def ec53842_1252_1_4330 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_4198

@[reducible] noncomputable def ec53842_1252_1_4339 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48357032784585166946304120) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48357032784585166946304120) ec53842_1252_1_313) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 48357032784585166946304120) ec53842_1252_1_313 ec53842_1252_1_2813 ec53842_1252_1_1668

@[reducible] noncomputable def ec53842_1252_1_4340 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) ec53842_1252_1_133) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) ec53842_1252_1_133 ec53842_1252_1_2813 ec53842_1252_1_1670

@[reducible] noncomputable def ec53842_1252_1_4341 :
    Nat :=
  ec53842_1252_1_3142 ec53842_1252_1_1863

@[reducible] noncomputable def ec53842_1252_1_4343 :
    Nat :=
  Nat.mul (nat_lit 1) ec53842_1252_1_4188

@[reducible] noncomputable def ec53842_1252_1_4345 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 653336699970331114869681998042718005170274304) ec53842_1252_1_4290

@[reducible] noncomputable def ec53842_1252_1_4346 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1352) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1352) ec53842_1252_1_111) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1352) ec53842_1252_1_111 ec53842_1252_1_2813 ec53842_1252_1_1775

@[reducible] noncomputable def ec53842_1252_1_4347 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6247538564456075083043115016763868285252403200) ec53842_1252_1_4243

@[reducible] noncomputable def ec53842_1252_1_4348 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20763508359450288047528906652204634295600) ec53842_1252_1_4301

@[reducible] noncomputable def ec53842_1252_1_4352 :
    Nat :=
  ec53842_1252_1_3155 ec53842_1252_1_2000

@[reducible] noncomputable def ec53842_1252_1_4355 :
    Nat :=
  ec53842_1252_1_4164 ec53842_1252_1_84

@[reducible] noncomputable def ec53842_1252_1_4356 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2140871539058939821703489597506278540679053312) ec53842_1252_1_4294

@[reducible] noncomputable def ec53842_1252_1_4360 :
    Nat :=
  ec53842_1252_1_4329 (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_4364 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1208925819614629174771724000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1208925819614629174771724000) ec53842_1252_1_114) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1208925819614629174771724000) ec53842_1252_1_114 ec53842_1252_1_2813 ec53842_1252_1_1442

@[reducible] noncomputable def ec53842_1252_1_4365 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3310089766545638466850400064921246918579400) ec53842_1252_1_4306

@[reducible] noncomputable def ec53842_1252_1_4368 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2176066475306332514589087402000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2176066475306332514589087402000) ec53842_1252_1_203) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2176066475306332514589087402000) ec53842_1252_1_203 ec53842_1252_1_2813 ec53842_1252_1_1594

@[reducible] noncomputable def ec53842_1252_1_4370 :
    Nat :=
  ec53842_1252_1_3571 ec53842_1252_1_1095

@[reducible] noncomputable def ec53842_1252_1_4372 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 169249614746048084468043740) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 169249614746048084468043740) ec53842_1252_1_58) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 169249614746048084468043740) ec53842_1252_1_58 ec53842_1252_1_2813 ec53842_1252_1_1748

@[reducible] noncomputable def ec53842_1252_1_4373 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1951035452224365405039452209157621699911154500) ec53842_1252_1_4293

@[reducible] noncomputable def ec53842_1252_1_4375 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 517201444892498625819050619845012173948) ec53842_1252_1_4181

@[reducible] noncomputable def ec53842_1252_1_4377 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14197686721937199277890067391448208508) ec53842_1252_1_4261

@[reducible] noncomputable def ec53842_1252_1_4378 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 116307449626109512305959039778160291577876) ec53842_1252_1_4218

@[reducible] noncomputable def ec53842_1252_1_4383 :
    Nat :=
  ec53842_1252_1_2905 ec53842_1252_1_2329

@[reducible] noncomputable def ec53842_1252_1_4386 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 332124457259796103210141292332006181200) ec53842_1252_1_4266

@[reducible] noncomputable def ec53842_1252_1_4387 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1208925819614629174771719000800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1208925819614629174771719000800) ec53842_1252_1_119) :=
  ec53842_1252_1_556 ec53842_1252_1_2813 ec53842_1252_1_1677

@[reducible] noncomputable def ec53842_1252_1_4388 :
    Nat :=
  ec53842_1252_1_3370 ec53842_1252_1_1721

@[reducible] noncomputable def ec53842_1252_1_4390 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14458752802590964930269699481200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14458752802590964930269699481200) ec53842_1252_1_90) :=
  ec53842_1252_1_461 ec53842_1252_1_2813 ec53842_1252_1_1591

@[reducible] noncomputable def ec53842_1252_1_4395 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83369143549551913809252967399098625141191480000) ec53842_1252_1_4316

@[reducible] noncomputable def ec53842_1252_1_4398 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 950737949639244690543631748020317560) ec53842_1252_1_4223

@[reducible] noncomputable def ec53842_1252_1_4400 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3600127704648171500445806374896543088) ec53842_1252_1_4199

@[reducible] noncomputable def ec53842_1252_1_4402 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3486039150627630854304923914368) ec53842_1252_1_4251

@[reducible] noncomputable def ec53842_1252_1_4405 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4835703278458516699086880) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278458516699086880) ec53842_1252_1_68) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4835703278458516699086880) ec53842_1252_1_68 ec53842_1252_1_2752 ec53842_1252_1_1647

@[reducible] noncomputable def ec53842_1252_1_4409 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 311537811512089657728718793760513196052) ec53842_1252_1_4276 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 311537811512089657728718793760513196052) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 311537811512089657728718793760513196052) ec53842_1252_1_4276) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 311537811512089657728718793760513196052) ec53842_1252_1_4276

@[reducible] noncomputable def ec53842_1252_1_4412 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 872305872233851041640412622529434379904500) ec53842_1252_1_4285

@[reducible] noncomputable def ec53842_1252_1_4413 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5776) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) ec53842_1252_1_284) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5776) ec53842_1252_1_284 ec53842_1252_1_2752 ec53842_1252_1_1502

@[reducible] noncomputable def ec53842_1252_1_4414 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 126752383275035493939602143762186440) ec53842_1252_1_4237

@[reducible] noncomputable def ec53842_1252_1_4415 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) ec53842_1252_1_224) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) ec53842_1252_1_224 ec53842_1252_1_2813 ec53842_1252_1_1390

@[reducible] noncomputable def ec53842_1252_1_4418 :
    Nat :=
  ec53842_1252_1_2746 ec53842_1252_1_2396

@[reducible] noncomputable def ec53842_1252_1_4422 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10128528054038388995581923219210440) ec53842_1252_1_4302

@[reducible] noncomputable def ec53842_1252_1_4424 :
    Nat :=
  ec53842_1252_1_2736 ec53842_1252_1_2480

@[reducible] noncomputable def ec53842_1252_1_4425 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14197686721937199277890067391448208508) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14197686721937199277890067391448208508) ec53842_1252_1_255) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14197686721937199277890067391448208508) ec53842_1252_1_255 ec53842_1252_1_2752 ec53842_1252_1_1750

@[reducible] noncomputable def ec53842_1252_1_4426 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13611192907819111256651340604668876161527200) ec53842_1252_1_4231

@[reducible] noncomputable def ec53842_1252_1_4427 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 332124457259796103210141292332005772000) ec53842_1252_1_4305

@[reducible] noncomputable def ec53842_1252_1_4428 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1773580496000225252146077836982722630556514133200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_115) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_115 ec53842_1252_1_2813 ec53842_1252_1_1517

@[reducible] noncomputable def ec53842_1252_1_4429 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5444517870734991237192767348376622333972) ec53842_1252_1_4295

@[reducible] noncomputable def ec53842_1252_1_4433 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 158456325028528675049646850108) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 158456325028528675049646850108) ec53842_1252_1_94) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 158456325028528675049646850108) ec53842_1252_1_94 ec53842_1252_1_2752 ec53842_1252_1_1409

@[reducible] noncomputable def ec53842_1252_1_4434 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) ec53842_1252_1_91) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) ec53842_1252_1_91 ec53842_1252_1_2813 ec53842_1252_1_1651

@[reducible] noncomputable def ec53842_1252_1_4437 :
    Nat :=
  Nat.mul (nat_lit 1) ec53842_1252_1_4234

@[reducible] noncomputable def ec53842_1252_1_4441 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 13611192907819111256651340604668876161527200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13611192907819111256651340604668876161527200) ec53842_1252_1_23) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 13611192907819111256651340604668876161527200) ec53842_1252_1_23 ec53842_1252_1_2813 ec53842_1252_1_1726

@[reducible] noncomputable def ec53842_1252_1_4443 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1267650598173055508220557280457523300) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1267650598173055508220557280457523300) ec53842_1252_1_126) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1267650598173055508220557280457523300) ec53842_1252_1_126 ec53842_1252_1_2813 ec53842_1252_1_1611

@[reducible] noncomputable def ec53842_1252_1_4446 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 19342813113834066796347696) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19342813113834066796347696) ec53842_1252_1_78) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 19342813113834066796347696) ec53842_1252_1_78 ec53842_1252_1_2752 ec53842_1252_1_1562

@[reducible] noncomputable def ec53842_1252_1_4448 :
    Nat :=
  Nat.mul (nat_lit 2) ec53842_1252_1_4272

@[reducible] noncomputable def ec53842_1252_1_4449 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 190658605344196358897279427811492541235300) ec53842_1252_1_4291

@[reducible] noncomputable def ec53842_1252_1_4450 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 49000660836615138741013749567003868790784) ec53842_1252_1_4226

@[reducible] noncomputable def ec53842_1252_1_4451 :
    Nat :=
  Nat.mul (nat_lit 100) ec53842_1252_1_4232

@[reducible] noncomputable def ec53842_1252_1_4452 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 872305872233851041640412622529441223911200) ec53842_1252_1_4182

@[reducible] noncomputable def ec53842_1252_1_4456 :
    Nat :=
  Nat.mul (nat_lit 18446744073709551616) ec53842_1252_1_4292

@[reducible] noncomputable def ec53842_1252_1_4457 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10883591223599295816002223550863929053282304) ec53842_1252_1_4298

@[reducible] noncomputable def ec53842_1252_1_4463 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 311537811512089657728718793760513196052) ec53842_1252_1_4276

@[reducible] noncomputable def ec53842_1252_1_4464 :
    Nat :=
  ec53842_1252_1_3367 ec53842_1252_1_1535

@[reducible] noncomputable def ec53842_1252_1_4466 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 87150978765690771357622953620276300) ec53842_1252_1_4270

@[reducible] noncomputable def ec53842_1252_1_4468 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 116307449626109512305959039778160291577876) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 116307449626109512305959039778160291577876) ec53842_1252_1_277) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 116307449626109512305959039778160291577876) ec53842_1252_1_277 ec53842_1252_1_2752 ec53842_1252_1_1597

@[reducible] noncomputable def ec53842_1252_1_4474 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7229376401295482465134849740800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7229376401295482465134849740800) ec53842_1252_1_123) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7229376401295482465134849740800) ec53842_1252_1_123 ec53842_1252_1_2813 ec53842_1252_1_1699

@[reducible] noncomputable def ec53842_1252_1_4476 :
    Nat :=
  Nat.mul (nat_lit 1) ec53842_1252_1_4272

@[reducible] noncomputable def ec53842_1252_1_4482 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_4233

@[reducible] noncomputable def ec53842_1252_1_4483 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 142750238123025875016552055780012) ec53842_1252_1_4200

@[reducible] noncomputable def ec53842_1252_1_4484 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 676) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 676) ec53842_1252_1_244) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 676) ec53842_1252_1_244 ec53842_1252_1_2813 ec53842_1252_1_1658

@[reducible] noncomputable def ec53842_1252_1_4489 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2176066475306332514589087402400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2176066475306332514589087402400) ec53842_1252_1_319) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2176066475306332514589087402400) ec53842_1252_1_319 ec53842_1252_1_2813 ec53842_1252_1_1632

@[reducible] noncomputable def ec53842_1252_1_4490 :
    Nat :=
  ec53842_1252_1_3162 ec53842_1252_1_2073

@[reducible] noncomputable def ec53842_1252_1_4492 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_4402

@[reducible] noncomputable def ec53842_1252_1_4495 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_4412

@[reducible] noncomputable def ec53842_1252_1_4496 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_4450

@[reducible] noncomputable def ec53842_1252_1_4497 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_4463

@[reducible] noncomputable def ec53842_1252_1_4498 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_4412

@[reducible] noncomputable def ec53842_1252_1_4499 :
    Nat :=
  ec53842_1252_1_104 ec53842_1252_1_4262

@[reducible] noncomputable def ec53842_1252_1_4503 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 316912649543263876763080495121039359)) ec53842_1252_1_4273

@[reducible] noncomputable def ec53842_1252_1_4504 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  ec53842_1252_1_773 ec53842_1252_1_3859

@[reducible] noncomputable def ec53842_1252_1_4507 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_4450

@[reducible] noncomputable def ec53842_1252_1_4514 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_4463

@[reducible] noncomputable def ec53842_1252_1_4517 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_4402

@[reducible] noncomputable def ec53842_1252_1_4522 :
    Nat :=
  ec53842_1252_1_3161 ec53842_1252_1_2190

@[reducible] noncomputable def ec53842_1252_1_4529 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 311537811512089657728718793760513196052) ec53842_1252_1_4463 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 311537811512089657728718793760513196052) ec53842_1252_1_4463

@[reducible] noncomputable def ec53842_1252_1_4533 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_4482

@[reducible] noncomputable def ec53842_1252_1_4538 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14197686721937199277890067391448208508) ec53842_1252_1_4377

@[reducible] noncomputable def ec53842_1252_1_4540 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 126752383275035493939602143762186440) ec53842_1252_1_4414

@[reducible] noncomputable def ec53842_1252_1_4546 :
    Nat :=
  ec53842_1252_1_4514 (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_4552 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2140871539058939821703489597506278540679053312) ec53842_1252_1_4356

@[reducible] noncomputable def ec53842_1252_1_4554 :
    Nat :=
  ec53842_1252_1_4497 (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_4563 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec53842_1252_1_62) :=
  ec53842_1252_1_539 ec53842_1252_1_2752 ec53842_1252_1_2058

@[reducible] noncomputable def ec53842_1252_1_4565 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10128528054038388995581923219210440) ec53842_1252_1_4422

@[reducible] noncomputable def ec53842_1252_1_4568 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 332124457259796103210141292332006181200) ec53842_1252_1_4386

@[reducible] noncomputable def ec53842_1252_1_4569 :
    Nat :=
  ec53842_1252_1_3142 ec53842_1252_1_2305

@[reducible] noncomputable def ec53842_1252_1_4571 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20763508359450288047528906652204634295600) ec53842_1252_1_4348

@[reducible] noncomputable def ec53842_1252_1_4574 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5444517870734991237192767348376622333972) ec53842_1252_1_4429

@[reducible] noncomputable def ec53842_1252_1_4577 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13611192907819111256651340604668876161527200) ec53842_1252_1_4426

@[reducible] noncomputable def ec53842_1252_1_4578 :
    Nat :=
  ec53842_1252_1_3116 ec53842_1252_1_2305

@[reducible] noncomputable def ec53842_1252_1_4581 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 653336699970331114869681998042718005170274304) ec53842_1252_1_4345

@[reducible] noncomputable def ec53842_1252_1_4590 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3310089766545638466850400064921246918579400) ec53842_1252_1_4365

@[reducible] noncomputable def ec53842_1252_1_4596 :
    Nat :=
  ec53842_1252_1_3138 ec53842_1252_1_2190

@[reducible] noncomputable def ec53842_1252_1_4597 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 332124457259796103210141292332005772000) ec53842_1252_1_4427

@[reducible] noncomputable def ec53842_1252_1_4599 :
    Nat :=
  ec53842_1252_1_4492 (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_4600 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10883591223599295816002223550863929053282304) ec53842_1252_1_4457

@[reducible] noncomputable def ec53842_1252_1_4605 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 116307449626109512305959039778160291577876) ec53842_1252_1_4378

@[reducible] noncomputable def ec53842_1252_1_4606 :
    Nat :=
  ec53842_1252_1_3962 ec53842_1252_1_778

@[reducible] noncomputable def ec53842_1252_1_4608 :
    Nat :=
  ec53842_1252_1_3127 ec53842_1252_1_2276

@[reducible] noncomputable def ec53842_1252_1_4614 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83369143549551913809252967399098625141191480000) ec53842_1252_1_4395

@[reducible] noncomputable def ec53842_1252_1_4615 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 872305872233851041640412622529441223911200) ec53842_1252_1_4452

@[reducible] noncomputable def ec53842_1252_1_4617 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 87150978765690771357622953620276300) ec53842_1252_1_4466

@[reducible] noncomputable def ec53842_1252_1_4620 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1951035452224365405039452209157621699911154500) ec53842_1252_1_4373

@[reducible] noncomputable def ec53842_1252_1_4622 :
    Nat :=
  Nat.mul (nat_lit 65536) ec53842_1252_1_4464

@[reducible] noncomputable def ec53842_1252_1_4626 :
    Nat :=
  ec53842_1252_1_4330 ec53842_1252_1_245

@[reducible] noncomputable def ec53842_1252_1_4633 :
    Nat :=
  ec53842_1252_1_4325 ec53842_1252_1_58

@[reducible] noncomputable def ec53842_1252_1_4637 :
    Nat :=
  ec53842_1252_1_3361 ec53842_1252_1_2049

@[reducible] noncomputable def ec53842_1252_1_4639 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 517201444892498625819050619845012173948) ec53842_1252_1_4375

@[reducible] noncomputable def ec53842_1252_1_4640 :
    Nat :=
  ec53842_1252_1_3367 ec53842_1252_1_2049

@[reducible] noncomputable def ec53842_1252_1_4642 :
    Nat :=
  ec53842_1252_1_4164 ec53842_1252_1_494

@[reducible] noncomputable def ec53842_1252_1_4643 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 950737949639244690543631748020317560) ec53842_1252_1_4398

@[reducible] noncomputable def ec53842_1252_1_4649 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 142750238123025875016552055780012) ec53842_1252_1_4483

@[reducible] noncomputable def ec53842_1252_1_4651 :
    Nat :=
  ec53842_1252_1_3140 ec53842_1252_1_2249

@[reducible] noncomputable def ec53842_1252_1_4655 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 190658605344196358897279427811492541235300) ec53842_1252_1_4449

@[reducible] noncomputable def ec53842_1252_1_4657 :
    Nat :=
  ec53842_1252_1_3113 ec53842_1252_1_2149

@[reducible] noncomputable def ec53842_1252_1_4663 :
    Nat :=
  Nat.mul (nat_lit 70) ec53842_1252_1_4360

@[reducible] noncomputable def ec53842_1252_1_4667 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20615485181679236) ec53842_1252_1_807 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20615485181679236) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20615485181679236) ec53842_1252_1_807) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20615485181679236) ec53842_1252_1_807 ec53842_1252_1_3781

@[reducible] noncomputable def ec53842_1252_1_4669 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3600127704648171500445806374896543088) ec53842_1252_1_4400

@[reducible] noncomputable def ec53842_1252_1_4671 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6247538564456075083043115016763868285252403200) ec53842_1252_1_4347

@[reducible] noncomputable def ec53842_1252_1_4673 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_4574

@[reducible] noncomputable def ec53842_1252_1_4675 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_4574

@[reducible] noncomputable def ec53842_1252_1_4678 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_4581

@[reducible] noncomputable def ec53842_1252_1_4684 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_4600

@[reducible] noncomputable def ec53842_1252_1_4689 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_4581

@[reducible] noncomputable def ec53842_1252_1_4692 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_4600

@[reducible] noncomputable def ec53842_1252_1_4716 :
    Nat :=
  ec53842_1252_1_3571 ec53842_1252_1_1834

@[reducible] noncomputable def ec53842_1252_1_4717 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec53842_1252_1_4606

@[reducible] noncomputable def ec53842_1252_1_4720 :
    Nat :=
  ec53842_1252_1_3138 ec53842_1252_1_2423

@[reducible] noncomputable def ec53842_1252_1_4735 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3600127704648171500445806374896543088) ec53842_1252_1_4669

@[reducible] noncomputable def ec53842_1252_1_4737 :
    Nat :=
  Nat.mul (nat_lit 2) ec53842_1252_1_4626

@[reducible] noncomputable def ec53842_1252_1_4743 :
    Nat :=
  Nat.mul (nat_lit 100) ec53842_1252_1_4633

@[reducible] noncomputable def ec53842_1252_1_4746 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 872305872233851041640412622529441223911200) ec53842_1252_1_4615

@[reducible] noncomputable def ec53842_1252_1_4747 :
    Nat :=
  ec53842_1252_1_3113 ec53842_1252_1_2415

@[reducible] noncomputable def ec53842_1252_1_4749 :
    Nat :=
  Nat.mul (nat_lit 11000) ec53842_1252_1_4578

@[reducible] noncomputable def ec53842_1252_1_4752 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10128528054038388995581923219210440) ec53842_1252_1_4565

@[reducible] noncomputable def ec53842_1252_1_4753 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 87150978765690771357622953620276300) ec53842_1252_1_4617

@[reducible] noncomputable def ec53842_1252_1_4754 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20763508359450288047528906652204634295600) ec53842_1252_1_4571

@[reducible] noncomputable def ec53842_1252_1_4755 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_4533

@[reducible] noncomputable def ec53842_1252_1_4760 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3310089766545638466850400064921246918579400) ec53842_1252_1_4590

@[reducible] noncomputable def ec53842_1252_1_4763 :
    Nat :=
  ec53842_1252_1_4514 ec53842_1252_1_318

@[reducible] noncomputable def ec53842_1252_1_4768 :
    Nat :=
  ec53842_1252_1_3131 ec53842_1252_1_2361

@[reducible] noncomputable def ec53842_1252_1_4773 :
    Nat :=
  Nat.mul (nat_lit 5000) ec53842_1252_1_4569

@[reducible] noncomputable def ec53842_1252_1_4775 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 116307449626109512305959039778160291577876) ec53842_1252_1_4605

@[reducible] noncomputable def ec53842_1252_1_4777 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83369143549551913809252967399098625141191480000) ec53842_1252_1_4614

@[reducible] noncomputable def ec53842_1252_1_4780 :
    Nat :=
  ec53842_1252_1_4496 ec53842_1252_1_172

@[reducible] noncomputable def ec53842_1252_1_4781 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec53842_1252_1_4546

@[reducible] noncomputable def ec53842_1252_1_4783 :
    Nat :=
  ec53842_1252_1_3117 ec53842_1252_1_2400

@[reducible] noncomputable def ec53842_1252_1_4784 :
    Nat :=
  ec53842_1252_1_3146 ec53842_1252_1_2415

@[reducible] noncomputable def ec53842_1252_1_4796 :
    Nat :=
  Nat.mul (nat_lit 18446744073709551616) ec53842_1252_1_4554

@[reducible] noncomputable def ec53842_1252_1_4797 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14197686721937199277890067391448208508) ec53842_1252_1_4538

@[reducible] noncomputable def ec53842_1252_1_4801 :
    Nat :=
  ec53842_1252_1_3162 ec53842_1252_1_2361

@[reducible] noncomputable def ec53842_1252_1_4803 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6247538564456075083043115016763868285252403200) ec53842_1252_1_4671

@[reducible] noncomputable def ec53842_1252_1_4807 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 126752383275035493939602143762186440) ec53842_1252_1_4540

@[reducible] noncomputable def ec53842_1252_1_4809 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 142750238123025875016552055780012) ec53842_1252_1_4649

@[reducible] noncomputable def ec53842_1252_1_4814 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1951035452224365405039452209157621699911154500) ec53842_1252_1_4620

@[reducible] noncomputable def ec53842_1252_1_4823 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2140871539058939821703489597506278540679053312) ec53842_1252_1_4552

@[reducible] noncomputable def ec53842_1252_1_4824 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 332124457259796103210141292332005772000) ec53842_1252_1_4597

@[reducible] noncomputable def ec53842_1252_1_4827 :
    Nat :=
  ec53842_1252_1_2915 ec53842_1252_1_2578

@[reducible] noncomputable def ec53842_1252_1_4832 :
    Nat :=
  ec53842_1252_1_3367 ec53842_1252_1_2209

@[reducible] noncomputable def ec53842_1252_1_4833 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 190658605344196358897279427811492541235300) ec53842_1252_1_4655

@[reducible] noncomputable def ec53842_1252_1_4835 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 517201444892498625819050619845012173948) ec53842_1252_1_4639

@[reducible] noncomputable def ec53842_1252_1_4837 :
    Nat :=
  ec53842_1252_1_4497 ec53842_1252_1_318

@[reducible] noncomputable def ec53842_1252_1_4838 :
    Nat :=
  Nat.add (nat_lit 0) ec53842_1252_1_4546

@[reducible] noncomputable def ec53842_1252_1_4840 :
    Nat :=
  ec53842_1252_1_3142 ec53842_1252_1_2455

@[reducible] noncomputable def ec53842_1252_1_4844 :
    Nat :=
  ec53842_1252_1_4507 ec53842_1252_1_172

@[reducible] noncomputable def ec53842_1252_1_4845 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13611192907819111256651340604668876161527200) ec53842_1252_1_4577

@[reducible] noncomputable def ec53842_1252_1_4848 :
    Nat :=
  ec53842_1252_1_4675 (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_4850 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 950737949639244690543631748020317560) ec53842_1252_1_4643

@[reducible] noncomputable def ec53842_1252_1_4855 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 332124457259796103210141292332006181200) ec53842_1252_1_4568

@[reducible] noncomputable def ec53842_1252_1_4856 :
    Nat :=
  ec53842_1252_1_3140 ec53842_1252_1_2465

@[reducible] noncomputable def ec53842_1252_1_4868 :
    Nat → Nat :=
  Nat.add ec53842_1252_1_4796

@[reducible] noncomputable def ec53842_1252_1_4876 :
    Nat → Nat :=
  Nat.add ec53842_1252_1_4768

@[reducible] noncomputable def ec53842_1252_1_4880 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2319450368) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2319450368) ec53842_1252_1_417) :=
  ec53842_1252_1_726 ec53842_1252_1_2167 ec53842_1252_1_2727

@[reducible] noncomputable def ec53842_1252_1_4887 :
    Nat :=
  ec53842_1252_1_4168 ec53842_1252_1_1271

@[reducible] noncomputable def ec53842_1252_1_4889 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 950737949639244690543631748020317560) ec53842_1252_1_4850

@[reducible] noncomputable def ec53842_1252_1_4891 :
    Nat :=
  ec53842_1252_1_3140 ec53842_1252_1_2625

@[reducible] noncomputable def ec53842_1252_1_4892 :
    Nat :=
  ec53842_1252_1_3117 ec53842_1252_1_2631

@[reducible] noncomputable def ec53842_1252_1_4895 :
    Nat :=
  ec53842_1252_1_3155 ec53842_1252_1_2625

@[reducible] noncomputable def ec53842_1252_1_4898 :
    Nat :=
  ec53842_1252_1_4507 ec53842_1252_1_414

@[reducible] noncomputable def ec53842_1252_1_4901 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10128528054038388995581923219210440) ec53842_1252_1_4752

@[reducible] noncomputable def ec53842_1252_1_4903 :
    Nat :=
  ec53842_1252_1_4517 ec53842_1252_1_351

@[reducible] noncomputable def ec53842_1252_1_4915 :
    Nat :=
  ec53842_1252_1_4514 ec53842_1252_1_364

@[reducible] noncomputable def ec53842_1252_1_4919 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6247538564456075083043115016763868285252403200) ec53842_1252_1_4803

@[reducible] noncomputable def ec53842_1252_1_4920 :
    Nat :=
  ec53842_1252_1_3573 ec53842_1252_1_2308

@[reducible] noncomputable def ec53842_1252_1_4932 :
    Nat :=
  ec53842_1252_1_3968 ec53842_1252_1_1411

@[reducible] noncomputable def ec53842_1252_1_4935 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3310089766545638466850400064921246918579400) ec53842_1252_1_4760

@[reducible] noncomputable def ec53842_1252_1_4940 :
    Nat :=
  Nat.mul (nat_lit 65536) ec53842_1252_1_4720

@[reducible] noncomputable def ec53842_1252_1_4944 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2140871539058939821703489597506278540679053312) ec53842_1252_1_4823

@[reducible] noncomputable def ec53842_1252_1_4946 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3600127704648171500445806374896543088) ec53842_1252_1_4735

@[reducible] noncomputable def ec53842_1252_1_4947 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20763508359450288047528906652204634295600) ec53842_1252_1_4754

@[reducible] noncomputable def ec53842_1252_1_4950 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 126752383275035493939602143762186440) ec53842_1252_1_4807

@[reducible] noncomputable def ec53842_1252_1_4954 :
    Nat :=
  ec53842_1252_1_4330 ec53842_1252_1_772

@[reducible] noncomputable def ec53842_1252_1_4958 :
    Nat :=
  ec53842_1252_1_3374 ec53842_1252_1_2426

@[reducible] noncomputable def ec53842_1252_1_4961 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13611192907819111256651340604668876161527200) ec53842_1252_1_4845

@[reducible] noncomputable def ec53842_1252_1_4965 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 190658605344196358897279427811492541235300) ec53842_1252_1_4833

@[reducible] noncomputable def ec53842_1252_1_4970 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_4755

@[reducible] noncomputable def ec53842_1252_1_4971 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 332124457259796103210141292332005772000) ec53842_1252_1_4824

@[reducible] noncomputable def ec53842_1252_1_4972 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec53842_1252_1_4848

@[reducible] noncomputable def ec53842_1252_1_4974 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 517201444892498625819050619845012173948) ec53842_1252_1_4835

@[reducible] noncomputable def ec53842_1252_1_4979 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 116307449626109512305959039778160291577876) ec53842_1252_1_4775

@[reducible] noncomputable def ec53842_1252_1_4980 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83369143549551913809252967399098625141191480000) ec53842_1252_1_4777

@[reducible] noncomputable def ec53842_1252_1_4986 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 872305872233851041640412622529441223911200) ec53842_1252_1_4746

@[reducible] noncomputable def ec53842_1252_1_4988 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1951035452224365405039452209157621699911154500) ec53842_1252_1_4814

@[reducible] noncomputable def ec53842_1252_1_4998 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 332124457259796103210141292332006181200) ec53842_1252_1_4855

@[reducible] noncomputable def ec53842_1252_1_5003 :
    Nat :=
  ec53842_1252_1_3131 ec53842_1252_1_2584

@[reducible] noncomputable def ec53842_1252_1_5007 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 87150978765690771357622953620276300) ec53842_1252_1_4753

@[reducible] noncomputable def ec53842_1252_1_5008 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 142750238123025875016552055780012) ec53842_1252_1_4809

@[reducible] noncomputable def ec53842_1252_1_5010 :
    Nat :=
  ec53842_1252_1_3370 ec53842_1252_1_2426

@[reducible] noncomputable def ec53842_1252_1_5011 :
    Nat :=
  ec53842_1252_1_3142 ec53842_1252_1_2595

@[reducible] noncomputable def ec53842_1252_1_5013 :
    Nat :=
  Nat.mul (nat_lit 10) ec53842_1252_1_4832

@[reducible] noncomputable def ec53842_1252_1_5016 :
    Nat :=
  ec53842_1252_1_3116 ec53842_1252_1_2595

@[reducible] noncomputable def ec53842_1252_1_5019 :
    Nat :=
  ec53842_1252_1_3962 ec53842_1252_1_1411

@[reducible] noncomputable def ec53842_1252_1_5020 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14197686721937199277890067391448208508) ec53842_1252_1_4797

@[reducible] noncomputable def ec53842_1252_1_5025 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 26296400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26296400) ec53842_1252_1_819) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 26296400) ec53842_1252_1_819 ec53842_1252_1_331 ec53842_1252_1_3886

@[reducible] noncomputable def ec53842_1252_1_5044 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 77884452878022414360403450493383213054)) ec53842_1252_1_4838

@[reducible] noncomputable def ec53842_1252_1_5045 :
    Nat → Nat :=
  Nat.add ec53842_1252_1_5016

@[reducible] noncomputable def ec53842_1252_1_5046 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3236) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3236) ec53842_1252_1_635) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3236) ec53842_1252_1_635 ec53842_1252_1_340 ec53842_1252_1_3881

@[reducible] noncomputable def ec53842_1252_1_5048 :
    (ι : Type) → Fintype ι → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec53842_1252_1_519) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C : Nat) ↦ ec53842_1252_1_1663 C (ec53842_1252_1_4005 ι ec_h0 C)

@[reducible] noncomputable def ec53842_1252_1_5055 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 190658605344196358897279427811492541235300) ec53842_1252_1_4965

@[reducible] noncomputable def ec53842_1252_1_5056 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 126752383275035493939602143762186440) ec53842_1252_1_4950

@[reducible] noncomputable def ec53842_1252_1_5059 :
    Nat :=
  ec53842_1252_1_4492 ec53842_1252_1_724

@[reducible] noncomputable def ec53842_1252_1_5063 :
    Nat :=
  ec53842_1252_1_3127 ec53842_1252_1_2800

@[reducible] noncomputable def ec53842_1252_1_5069 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20763508359450288047528906652204634295600) ec53842_1252_1_4947

@[reducible] noncomputable def ec53842_1252_1_5074 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13611192907819111256651340604668876161527200) ec53842_1252_1_4961

@[reducible] noncomputable def ec53842_1252_1_5077 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2140871539058939821703489597506278540679053312) ec53842_1252_1_4944

@[reducible] noncomputable def ec53842_1252_1_5078 :
    Nat :=
  ec53842_1252_1_3131 ec53842_1252_1_2882

@[reducible] noncomputable def ec53842_1252_1_5079 :
    Nat :=
  ec53842_1252_1_4517 ec53842_1252_1_724

@[reducible] noncomputable def ec53842_1252_1_5086 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_4970

@[reducible] noncomputable def ec53842_1252_1_5087 :
    Nat :=
  ec53842_1252_1_4326 ec53842_1252_1_1300

@[reducible] noncomputable def ec53842_1252_1_5088 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 332124457259796103210141292332005772000) ec53842_1252_1_4971

@[reducible] noncomputable def ec53842_1252_1_5089 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6247538564456075083043115016763868285252403200) ec53842_1252_1_4919

@[reducible] noncomputable def ec53842_1252_1_5093 :
    Nat :=
  ec53842_1252_1_3140 ec53842_1252_1_2801

@[reducible] noncomputable def ec53842_1252_1_5094 :
    Nat :=
  Nat.mul (nat_lit 65536) ec53842_1252_1_5003

@[reducible] noncomputable def ec53842_1252_1_5109 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10128528054038388995581923219210440) ec53842_1252_1_4901

@[reducible] noncomputable def ec53842_1252_1_5110 :
    Nat :=
  Nat.add (nat_lit 0) ec53842_1252_1_4915

@[reducible] noncomputable def ec53842_1252_1_5111 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 332124457259796103210141292332006181200) ec53842_1252_1_4998

@[reducible] noncomputable def ec53842_1252_1_5113 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 872305872233851041640412622529441223911200) ec53842_1252_1_4986

@[reducible] noncomputable def ec53842_1252_1_5115 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3310089766545638466850400064921246918579400) ec53842_1252_1_4935

@[reducible] noncomputable def ec53842_1252_1_5116 :
    Nat :=
  ec53842_1252_1_3968 ec53842_1252_1_1871

@[reducible] noncomputable def ec53842_1252_1_5118 :
    Nat :=
  ec53842_1252_1_3155 ec53842_1252_1_2801

@[reducible] noncomputable def ec53842_1252_1_5119 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 142750238123025875016552055780012) ec53842_1252_1_5008

@[reducible] noncomputable def ec53842_1252_1_5120 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83369143549551913809252967399098625141191480000) ec53842_1252_1_4980

@[reducible] noncomputable def ec53842_1252_1_5125 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1951035452224365405039452209157621699911154500) ec53842_1252_1_4988

@[reducible] noncomputable def ec53842_1252_1_5130 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3600127704648171500445806374896543088) ec53842_1252_1_4946

@[reducible] noncomputable def ec53842_1252_1_5137 :
    Nat :=
  ec53842_1252_1_4497 ec53842_1252_1_846

@[reducible] noncomputable def ec53842_1252_1_5139 :
    Nat :=
  ec53842_1252_1_4495 ec53842_1252_1_643

@[reducible] noncomputable def ec53842_1252_1_5140 :
    Nat :=
  ec53842_1252_1_3146 ec53842_1252_1_2761

@[reducible] noncomputable def ec53842_1252_1_5142 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14197686721937199277890067391448208508) ec53842_1252_1_5020

@[reducible] noncomputable def ec53842_1252_1_5144 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 116307449626109512305959039778160291577876) ec53842_1252_1_4979

@[reducible] noncomputable def ec53842_1252_1_5147 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 517201444892498625819050619845012173948) ec53842_1252_1_4974

@[reducible] noncomputable def ec53842_1252_1_5149 :
    Nat :=
  ec53842_1252_1_4514 ec53842_1252_1_846

@[reducible] noncomputable def ec53842_1252_1_5153 :
    Nat :=
  ec53842_1252_1_3161 ec53842_1252_1_2776

@[reducible] noncomputable def ec53842_1252_1_5157 :
    Nat :=
  Nat.add ec53842_1252_1_3008 ec53842_1252_1_2838

@[reducible] noncomputable def ec53842_1252_1_5158 :
    Nat :=
  ec53842_1252_1_3116 ec53842_1252_1_2809

@[reducible] noncomputable def ec53842_1252_1_5159 :
    Nat :=
  ec53842_1252_1_3113 ec53842_1252_1_2761

@[reducible] noncomputable def ec53842_1252_1_5162 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 87150978765690771357622953620276300) ec53842_1252_1_5007

@[reducible] noncomputable def ec53842_1252_1_5163 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 950737949639244690543631748020317560) ec53842_1252_1_4889

@[reducible] noncomputable def ec53842_1252_1_5170 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_5056

@[reducible] noncomputable def ec53842_1252_1_5171 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) ec53842_1252_1_85) :=
  ec53842_1252_1_435 ec53842_1252_1_3781 ec53842_1252_1_1697

@[reducible] noncomputable def ec53842_1252_1_5173 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_5119

@[reducible] noncomputable def ec53842_1252_1_5176 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_5162

@[reducible] noncomputable def ec53842_1252_1_5180 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_5119

@[reducible] noncomputable def ec53842_1252_1_5181 :
    Nat → Nat :=
  Nat.add ec53842_1252_1_5149

@[reducible] noncomputable def ec53842_1252_1_5184 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_5109

@[reducible] noncomputable def ec53842_1252_1_5185 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_5109

@[reducible] noncomputable def ec53842_1252_1_5190 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_5074

@[reducible] noncomputable def ec53842_1252_1_5194 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_5074

@[reducible] noncomputable def ec53842_1252_1_5196 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_5056

@[reducible] noncomputable def ec53842_1252_1_5198 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_5162

@[reducible] noncomputable def ec53842_1252_1_5200 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3600127704648171500445806374896543088) ec53842_1252_1_5130

@[reducible] noncomputable def ec53842_1252_1_5201 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 116307449626109512305959039778160291577876) ec53842_1252_1_5144

@[reducible] noncomputable def ec53842_1252_1_5204 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 190658605344196358897279427811492541235300) ec53842_1252_1_5055

@[reducible] noncomputable def ec53842_1252_1_5205 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 332124457259796103210141292332005772000) ec53842_1252_1_5088

@[reducible] noncomputable def ec53842_1252_1_5206 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14197686721937199277890067391448208508) ec53842_1252_1_5142

@[reducible] noncomputable def ec53842_1252_1_5215 :
    Nat :=
  ec53842_1252_1_4497 ec53842_1252_1_1091

@[reducible] noncomputable def ec53842_1252_1_5226 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6247538564456075083043115016763868285252403200) ec53842_1252_1_5089

@[reducible] noncomputable def ec53842_1252_1_5229 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 872305872233851041640412622529441223911200) ec53842_1252_1_5113

@[reducible] noncomputable def ec53842_1252_1_5239 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 332124457259796103210141292332006181200) ec53842_1252_1_5111

@[reducible] noncomputable def ec53842_1252_1_5242 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_5086

@[reducible] noncomputable def ec53842_1252_1_5243 :
    Nat :=
  ec53842_1252_1_5198 (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_5248 :
    Nat :=
  Nat.mul (nat_lit 65536) ec53842_1252_1_5118

@[reducible] noncomputable def ec53842_1252_1_5252 :
    Nat :=
  Nat.mul (nat_lit 65536) ec53842_1252_1_5140

@[reducible] noncomputable def ec53842_1252_1_5253 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83369143549551913809252967399098625141191480000) ec53842_1252_1_5120

@[reducible] noncomputable def ec53842_1252_1_5258 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3310089766545638466850400064921246918579400) ec53842_1252_1_5115

@[reducible] noncomputable def ec53842_1252_1_5261 :
    Nat :=
  ec53842_1252_1_4329 ec53842_1252_1_1443

@[reducible] noncomputable def ec53842_1252_1_5274 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 517201444892498625819050619845012173948) ec53842_1252_1_5147

@[reducible] noncomputable def ec53842_1252_1_5276 :
    Nat :=
  ec53842_1252_1_4492 ec53842_1252_1_1233

@[reducible] noncomputable def ec53842_1252_1_5279 :
    Nat :=
  ec53842_1252_1_3374 ec53842_1252_1_2797

@[reducible] noncomputable def ec53842_1252_1_5281 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20763508359450288047528906652204634295600) ec53842_1252_1_5069

@[reducible] noncomputable def ec53842_1252_1_5282 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1951035452224365405039452209157621699911154500) ec53842_1252_1_5125

@[reducible] noncomputable def ec53842_1252_1_5284 :
    Nat :=
  ec53842_1252_1_3370 ec53842_1252_1_2797

@[reducible] noncomputable def ec53842_1252_1_5286 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2140871539058939821703489597506278540679053312) ec53842_1252_1_5077

@[reducible] noncomputable def ec53842_1252_1_5287 :
    Nat :=
  ec53842_1252_1_4330 ec53842_1252_1_1544

@[reducible] noncomputable def ec53842_1252_1_5289 :
    Nat :=
  Nat.mul (nat_lit 65536) ec53842_1252_1_5158

@[reducible] noncomputable def ec53842_1252_1_5293 :
    Nat :=
  ec53842_1252_1_4326 ec53842_1252_1_1544

@[reducible] noncomputable def ec53842_1252_1_5294 :
    Nat :=
  ec53842_1252_1_4498 ec53842_1252_1_1075

@[reducible] noncomputable def ec53842_1252_1_5295 :
    Nat :=
  Nat.add ec53842_1252_1_3022 ec53842_1252_1_3078

@[reducible] noncomputable def ec53842_1252_1_5298 :
    Nat :=
  ec53842_1252_1_4517 ec53842_1252_1_1233

@[reducible] noncomputable def ec53842_1252_1_5299 :
    Nat :=
  ec53842_1252_1_5180 (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_5309 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 950737949639244690543631748020317560) ec53842_1252_1_5163

@[reducible] noncomputable def ec53842_1252_1_5315 :
    Nat :=
  Nat.mul (nat_lit 65536) ec53842_1252_1_5078

@[reducible] noncomputable def ec53842_1252_1_5318 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_5281

@[reducible] noncomputable def ec53842_1252_1_5320 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) ec53842_1252_1_377) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) ec53842_1252_1_377 ec53842_1252_1_328 ec53842_1252_1_4434

@[reducible] noncomputable def ec53842_1252_1_5321 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5776) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) ec53842_1252_1_505) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5776) ec53842_1252_1_505 ec53842_1252_1_329 ec53842_1252_1_4413

@[reducible] noncomputable def ec53842_1252_1_5323 :
    Nat :=
  ec53842_1252_1_282 ec53842_1252_1_5110

@[reducible] noncomputable def ec53842_1252_1_5328 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) ec53842_1252_1_420) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) ec53842_1252_1_420 ec53842_1252_1_327 ec53842_1252_1_4415

@[reducible] noncomputable def ec53842_1252_1_5330 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_5281

@[reducible] noncomputable def ec53842_1252_1_5336 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3600127704648171500445806374896543088) ec53842_1252_1_5200

@[reducible] noncomputable def ec53842_1252_1_5342 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 116307449626109512305959039778160291577876) ec53842_1252_1_5201

@[reducible] noncomputable def ec53842_1252_1_5347 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec53842_1252_1_5299

@[reducible] noncomputable def ec53842_1252_1_5357 :
    Nat :=
  ec53842_1252_1_4498 ec53842_1252_1_1383

@[reducible] noncomputable def ec53842_1252_1_5359 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 190658605344196358897279427811492541235300) ec53842_1252_1_5204

@[reducible] noncomputable def ec53842_1252_1_5374 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 332124457259796103210141292332006181200) ec53842_1252_1_5239

@[reducible] noncomputable def ec53842_1252_1_5376 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3310089766545638466850400064921246918579400) ec53842_1252_1_5258

@[reducible] noncomputable def ec53842_1252_1_5379 :
    Nat :=
  ec53842_1252_1_4495 ec53842_1252_1_1383

@[reducible] noncomputable def ec53842_1252_1_5380 :
    Nat :=
  ec53842_1252_1_4517 ec53842_1252_1_1464

@[reducible] noncomputable def ec53842_1252_1_5392 :
    Nat :=
  Nat.mul (nat_lit 65536) ec53842_1252_1_5279

@[reducible] noncomputable def ec53842_1252_1_5393 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 517201444892498625819050619845012173948) ec53842_1252_1_5274

@[reducible] noncomputable def ec53842_1252_1_5400 :
    Nat :=
  ec53842_1252_1_3968 ec53842_1252_1_2528

@[reducible] noncomputable def ec53842_1252_1_5402 :
    Nat :=
  ec53842_1252_1_3367 ec53842_1252_1_2931

@[reducible] noncomputable def ec53842_1252_1_5403 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_5242

@[reducible] noncomputable def ec53842_1252_1_5406 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83369143549551913809252967399098625141191480000) ec53842_1252_1_5253

@[reducible] noncomputable def ec53842_1252_1_5416 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec53842_1252_1_5243

@[reducible] noncomputable def ec53842_1252_1_5418 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2140871539058939821703489597506278540679053312) ec53842_1252_1_5286

@[reducible] noncomputable def ec53842_1252_1_5422 :
    Nat :=
  Nat.add ec53842_1252_1_2720 ec53842_1252_1_3752

@[reducible] noncomputable def ec53842_1252_1_5425 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 872305872233851041640412622529441223911200) ec53842_1252_1_5229

@[reducible] noncomputable def ec53842_1252_1_5430 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14197686721937199277890067391448208508) ec53842_1252_1_5206

@[reducible] noncomputable def ec53842_1252_1_5436 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6247538564456075083043115016763868285252403200) ec53842_1252_1_5226

@[reducible] noncomputable def ec53842_1252_1_5440 :
    Nat :=
  Nat.add (nat_lit 0) ec53842_1252_1_5299

@[reducible] noncomputable def ec53842_1252_1_5442 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1951035452224365405039452209157621699911154500) ec53842_1252_1_5282

@[reducible] noncomputable def ec53842_1252_1_5443 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 950737949639244690543631748020317560) ec53842_1252_1_5309

@[reducible] noncomputable def ec53842_1252_1_5444 :
    Nat :=
  Nat.add ec53842_1252_1_2616 ec53842_1252_1_3715

@[reducible] noncomputable def ec53842_1252_1_5445 :
    Nat :=
  Nat.mul (nat_lit 7) ec53842_1252_1_5294

@[reducible] noncomputable def ec53842_1252_1_5452 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 332124457259796103210141292332005772000) ec53842_1252_1_5205

@[reducible] noncomputable def ec53842_1252_1_5462 :
    Nat :=
  ec53842_1252_1_5190 ec53842_1252_1_23

@[reducible] noncomputable def ec53842_1252_1_5469 :
    (ι : Type) → Fintype ι → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 217780714829400616626524188132486102384640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 217780714829400616626524188132486102384640) ec53842_1252_1_526) :=
  fun (ι : Type) (ec_h0 : Fintype ι) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 217780714829400616626524188132486102384640) ec53842_1252_1_526 ec53842_1252_1_2813 (ec53842_1252_1_2919 ι ec_h0)

@[reducible] noncomputable def ec53842_1252_1_5477 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3600127704648171500445806374896543088) ec53842_1252_1_5336

@[reducible] noncomputable def ec53842_1252_1_5480 :
    Nat :=
  Nat.mul (nat_lit 1) ec53842_1252_1_5462

@[reducible] noncomputable def ec53842_1252_1_5481 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 332124457259796103210141292332005772000) ec53842_1252_1_5452

@[reducible] noncomputable def ec53842_1252_1_5486 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14197686721937199277890067391448208508) ec53842_1252_1_5430

@[reducible] noncomputable def ec53842_1252_1_5488 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 872305872233851041640412622529441223911200) ec53842_1252_1_5425

@[reducible] noncomputable def ec53842_1252_1_5489 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1951035452224365405039452209157621699911154500) ec53842_1252_1_5442

@[reducible] noncomputable def ec53842_1252_1_5491 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 332124457259796103210141292332006181200) ec53842_1252_1_5374

@[reducible] noncomputable def ec53842_1252_1_5492 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2140871539058939821703489597506278540679053312) ec53842_1252_1_5418

@[reducible] noncomputable def ec53842_1252_1_5493 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83369143549551913809252967399098625141191480000) ec53842_1252_1_5406

@[reducible] noncomputable def ec53842_1252_1_5510 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3310089766545638466850400064921246918579400) ec53842_1252_1_5376

@[reducible] noncomputable def ec53842_1252_1_5512 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 950737949639244690543631748020317560) ec53842_1252_1_5443

@[reducible] noncomputable def ec53842_1252_1_5521 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 116307449626109512305959039778160291577876) ec53842_1252_1_5342

@[reducible] noncomputable def ec53842_1252_1_5523 :
    Nat :=
  ec53842_1252_1_5180 ec53842_1252_1_393

@[reducible] noncomputable def ec53842_1252_1_5525 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 517201444892498625819050619845012173948) ec53842_1252_1_5393

@[reducible] noncomputable def ec53842_1252_1_5526 :
    Nat :=
  ec53842_1252_1_3571 ec53842_1252_1_3092

@[reducible] noncomputable def ec53842_1252_1_5537 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6247538564456075083043115016763868285252403200) ec53842_1252_1_5436

@[reducible] noncomputable def ec53842_1252_1_5538 :
    Nat :=
  Nat.add ec53842_1252_1_2901 ec53842_1252_1_3635

@[reducible] noncomputable def ec53842_1252_1_5539 :
    Nat :=
  ec53842_1252_1_4164 ec53842_1252_1_2550

@[reducible] noncomputable def ec53842_1252_1_5544 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_5403

@[reducible] noncomputable def ec53842_1252_1_5552 :
    Nat :=
  ec53842_1252_1_4498 ec53842_1252_1_2101

@[reducible] noncomputable def ec53842_1252_1_5555 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 190658605344196358897279427811492541235300) ec53842_1252_1_5359

@[reducible] noncomputable def ec53842_1252_1_5559 :
    Nat :=
  Nat.add ec53842_1252_1_3422 ec53842_1252_1_2932

@[reducible] noncomputable def ec53842_1252_1_5568 :
    Nat :=
  Nat.add ec53842_1252_1_3481 ec53842_1252_1_3011

@[reducible] noncomputable def ec53842_1252_1_5569 :
    Nat :=
  ec53842_1252_1_4497 ec53842_1252_1_1955

@[reducible] noncomputable def ec53842_1252_1_5586 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3486039150627630854304923914368) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3486039150627630854304923914368) ec53842_1252_1_351) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3486039150627630854304923914368) ec53842_1252_1_351 ec53842_1252_1_2752 ec53842_1252_1_3137

@[reducible] noncomputable def ec53842_1252_1_5589 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 148) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 148) ec53842_1252_1_512) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 148) ec53842_1252_1_512 ec53842_1252_1_2813 ec53842_1252_1_3111

@[reducible] noncomputable def ec53842_1252_1_5591 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5444517870734991237192767348376622333972) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5444517870734991237192767348376622333972) ec53842_1252_1_535) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5444517870734991237192767348376622333972) ec53842_1252_1_535 ec53842_1252_1_2752 ec53842_1252_1_3133

@[reducible] noncomputable def ec53842_1252_1_5596 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec53842_1252_1_464) :=
  ec53842_1252_1_841 ec53842_1252_1_2752 ec53842_1252_1_3104

@[reducible] noncomputable def ec53842_1252_1_5597 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83888720) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83888720) ec53842_1252_1_406) :=
  ec53842_1252_1_649 ec53842_1252_1_2813 ec53842_1252_1_3148

@[reducible] noncomputable def ec53842_1252_1_5600 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3486039150627630854305293009280) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3486039150627630854305293009280) ec53842_1252_1_408) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3486039150627630854305293009280) ec53842_1252_1_408 ec53842_1252_1_2752 ec53842_1252_1_3145

@[reducible] noncomputable def ec53842_1252_1_5603 :
    Nat :=
  ec53842_1252_1_1 ec53842_1252_1_5422

@[reducible] noncomputable def ec53842_1252_1_5606 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 142750238123025875016552055780012) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 142750238123025875016552055780012) ec53842_1252_1_393) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 142750238123025875016552055780012) ec53842_1252_1_393 ec53842_1252_1_2813 ec53842_1252_1_3112

@[reducible] noncomputable def ec53842_1252_1_5607 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2140871539058939821703489597506278540679053312) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2140871539058939821703489597506278540679053312) ec53842_1252_1_516) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2140871539058939821703489597506278540679053312) ec53842_1252_1_516 ec53842_1252_1_2752 ec53842_1252_1_3119

@[reducible] noncomputable def ec53842_1252_1_5611 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8388872) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8388872) ec53842_1252_1_493) :=
  ec53842_1252_1_670 ec53842_1252_1_2752 ec53842_1252_1_3128

@[reducible] noncomputable def ec53842_1252_1_5614 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3310089766545638466850400064921246918579400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3310089766545638466850400064921246918579400) ec53842_1252_1_525) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3310089766545638466850400064921246918579400) ec53842_1252_1_525 ec53842_1252_1_2813 ec53842_1252_1_3124

@[reducible] noncomputable def ec53842_1252_1_5615 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 33849922949209616893608014800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 33849922949209616893608014800) ec53842_1252_1_380) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 33849922949209616893608014800) ec53842_1252_1_380 ec53842_1252_1_2813 ec53842_1252_1_3135

@[reducible] noncomputable def ec53842_1252_1_5616 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 87150978765690771357622953620276300) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 87150978765690771357622953620276300) ec53842_1252_1_442) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 87150978765690771357622953620276300) ec53842_1252_1_442 ec53842_1252_1_2813 ec53842_1252_1_3130

@[reducible] noncomputable def ec53842_1252_1_5618 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 6666999162140651901363375885502)) ec53842_1252_1_5440

@[reducible] noncomputable def ec53842_1252_1_5628 :
    Nat :=
  Nat.add ec53842_1252_1_3265 ec53842_1252_1_3459

@[reducible] noncomputable def ec53842_1252_1_5629 :
    Nat :=
  ec53842_1252_1_5180 ec53842_1252_1_712

@[reducible] noncomputable def ec53842_1252_1_5642 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 872305872233851041640412622529441223911200) ec53842_1252_1_5488

@[reducible] noncomputable def ec53842_1252_1_5643 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14197686721937199277890067391448208508) ec53842_1252_1_5486

@[reducible] noncomputable def ec53842_1252_1_5644 :
    Nat :=
  ec53842_1252_1_4330 ec53842_1252_1_2553

@[reducible] noncomputable def ec53842_1252_1_5649 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 950737949639244690543631748020317560) ec53842_1252_1_5512

@[reducible] noncomputable def ec53842_1252_1_5652 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) ec53842_1252_1_85) :=
  fun (S : Nat) ↦ ec53842_1252_1_435 (ec53842_1252_1_4475 S) ec53842_1252_1_1697

@[reducible] noncomputable def ec53842_1252_1_5654 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 517201444892498625819050619845012173948) ec53842_1252_1_5525

@[reducible] noncomputable def ec53842_1252_1_5668 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 116307449626109512305959039778160291577876) ec53842_1252_1_5521

@[reducible] noncomputable def ec53842_1252_1_5676 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 332124457259796103210141292332006181200) ec53842_1252_1_5491

@[reducible] noncomputable def ec53842_1252_1_5678 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3310089766545638466850400064921246918579400) ec53842_1252_1_5510

@[reducible] noncomputable def ec53842_1252_1_5680 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2140871539058939821703489597506278540679053312) ec53842_1252_1_5492

@[reducible] noncomputable def ec53842_1252_1_5683 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) ec53842_1252_1_85) :=
  fun (c : Nat) ↦ ec53842_1252_1_435 (ec53842_1252_1_4353 c) ec53842_1252_1_1697

@[reducible] noncomputable def ec53842_1252_1_5686 :
    Nat :=
  Nat.mul (nat_lit 65536) ec53842_1252_1_5569

@[reducible] noncomputable def ec53842_1252_1_5687 :
    Nat :=
  ec53842_1252_1_5318 ec53842_1252_1_459

@[reducible] noncomputable def ec53842_1252_1_5688 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_5544

@[reducible] noncomputable def ec53842_1252_1_5692 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1951035452224365405039452209157621699911154500) ec53842_1252_1_5489

@[reducible] noncomputable def ec53842_1252_1_5699 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 332124457259796103210141292332005772000) ec53842_1252_1_5481

@[reducible] noncomputable def ec53842_1252_1_5706 :
    Nat :=
  ec53842_1252_1_5176 ec53842_1252_1_788

@[reducible] noncomputable def ec53842_1252_1_5708 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 190658605344196358897279427811492541235300) ec53842_1252_1_5555

@[reducible] noncomputable def ec53842_1252_1_5711 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83369143549551913809252967399098625141191480000) ec53842_1252_1_5493

@[reducible] noncomputable def ec53842_1252_1_5718 :
    Nat :=
  Nat.mul (nat_lit 2) ec53842_1252_1_5523

@[reducible] noncomputable def ec53842_1252_1_5724 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3600127704648171500445806374896543088) ec53842_1252_1_5477

@[reducible] noncomputable def ec53842_1252_1_5727 :
    Nat :=
  ec53842_1252_1_4168 ec53842_1252_1_2685

@[reducible] noncomputable def ec53842_1252_1_5732 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6247538564456075083043115016763868285252403200) ec53842_1252_1_5537

@[reducible] noncomputable def ec53842_1252_1_5737 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_5649

@[reducible] noncomputable def ec53842_1252_1_5738 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_5643

@[reducible] noncomputable def ec53842_1252_1_5742 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_5643

@[reducible] noncomputable def ec53842_1252_1_5743 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_5649

@[reducible] noncomputable def ec53842_1252_1_5750 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_5708

@[reducible] noncomputable def ec53842_1252_1_5751 :
    Nat :=
  ec53842_1252_1_104 ec53842_1252_1_5538

@[reducible] noncomputable def ec53842_1252_1_5753 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_5676

@[reducible] noncomputable def ec53842_1252_1_5759 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_5676

@[reducible] noncomputable def ec53842_1252_1_5760 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_5680

@[reducible] noncomputable def ec53842_1252_1_5763 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_5708

@[reducible] noncomputable def ec53842_1252_1_5768 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_5732

@[reducible] noncomputable def ec53842_1252_1_5772 :
    Nat :=
  ec53842_1252_1_162 ec53842_1252_1_5568

@[reducible] noncomputable def ec53842_1252_1_5773 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_5680

@[reducible] noncomputable def ec53842_1252_1_5774 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_5732

@[reducible] noncomputable def ec53842_1252_1_5775 :
    Nat :=
  Nat.add (nat_lit 0) ec53842_1252_1_5687

@[reducible] noncomputable def ec53842_1252_1_5778 :
    Nat :=
  ec53842_1252_1_5773 (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_5779 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3600127704648171500445806374896543088) ec53842_1252_1_5724

@[reducible] noncomputable def ec53842_1252_1_5782 :
    Nat :=
  Nat.mul (nat_lit 65536) ec53842_1252_1_5706

@[reducible] noncomputable def ec53842_1252_1_5784 :
    (ι : Type) → Fintype ι → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) ec53842_1252_1_85) :=
  fun (ι : Type) (ec_h0 : Fintype ι) ↦ ec53842_1252_1_435 (ec53842_1252_1_4530 ι ec_h0) ec53842_1252_1_1697

@[reducible] noncomputable def ec53842_1252_1_5785 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) ec53842_1252_1_85) :=
  fun (c : Nat) ↦ ec53842_1252_1_435 (ec53842_1252_1_4661 c) ec53842_1252_1_1697

@[reducible] noncomputable def ec53842_1252_1_5788 :
    (ι : Type) → Fintype ι → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) ec53842_1252_1_85) :=
  fun (ι : Type) (ec_h0 : Fintype ι) ↦ ec53842_1252_1_435 (ec53842_1252_1_4553 ι ec_h0) ec53842_1252_1_1697

@[reducible] noncomputable def ec53842_1252_1_5795 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec53842_1252_1_5687

@[reducible] noncomputable def ec53842_1252_1_5804 :
    Nat :=
  ec53842_1252_1_5176 ec53842_1252_1_1167

@[reducible] noncomputable def ec53842_1252_1_5811 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_5688

@[reducible] noncomputable def ec53842_1252_1_5812 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 872305872233851041640412622529441223911200) ec53842_1252_1_5642

@[reducible] noncomputable def ec53842_1252_1_5813 :
    Nat :=
  ec53842_1252_1_4164 ec53842_1252_1_2851

@[reducible] noncomputable def ec53842_1252_1_5819 :
    Nat :=
  ec53842_1252_1_4330 ec53842_1252_1_2613

@[reducible] noncomputable def ec53842_1252_1_5822 :
    Nat :=
  ec53842_1252_1_5742 (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_5823 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83369143549551913809252967399098625141191480000) ec53842_1252_1_5711

@[reducible] noncomputable def ec53842_1252_1_5827 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3310089766545638466850400064921246918579400) ec53842_1252_1_5678

@[reducible] noncomputable def ec53842_1252_1_5828 :
    Nat :=
  Nat.add ec53842_1252_1_2953 ec53842_1252_1_3956

@[reducible] noncomputable def ec53842_1252_1_5829 :
    Nat :=
  Nat.add ec53842_1252_1_3506 ec53842_1252_1_3423

@[reducible] noncomputable def ec53842_1252_1_5831 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 332124457259796103210141292332005772000) ec53842_1252_1_5699

@[reducible] noncomputable def ec53842_1252_1_5836 :
    Nat :=
  ec53842_1252_1_4692 ec53842_1252_1_2306

@[reducible] noncomputable def ec53842_1252_1_5837 :
    Nat :=
  ec53842_1252_1_5774 (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_5838 :
    Nat :=
  ec53842_1252_1_4514 ec53842_1252_1_2498

@[reducible] noncomputable def ec53842_1252_1_5841 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1951035452224365405039452209157621699911154500) ec53842_1252_1_5692

@[reducible] noncomputable def ec53842_1252_1_5842 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 517201444892498625819050619845012173948) ec53842_1252_1_5654

@[reducible] noncomputable def ec53842_1252_1_5852 :
    Nat :=
  ec53842_1252_1_4689 ec53842_1252_1_2164

@[reducible] noncomputable def ec53842_1252_1_5856 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 116307449626109512305959039778160291577876) ec53842_1252_1_5668

@[reducible] noncomputable def ec53842_1252_1_5867 :
    Nat :=
  ec53842_1252_1_5750 (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_5868 :
    Nat :=
  ec53842_1252_1_5759 (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_5876 :
    Nat :=
  ec53842_1252_1_3962 ec53842_1252_1_3070

@[reducible] noncomputable def ec53842_1252_1_5878 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_5831

@[reducible] noncomputable def ec53842_1252_1_5882 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_5827

@[reducible] noncomputable def ec53842_1252_1_5884 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_5831

@[reducible] noncomputable def ec53842_1252_1_5885 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_5779

@[reducible] noncomputable def ec53842_1252_1_5887 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_5827

@[reducible] noncomputable def ec53842_1252_1_5889 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_5779

@[reducible] noncomputable def ec53842_1252_1_5898 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 872305872233851041640412622529441223911200) ec53842_1252_1_5812

@[reducible] noncomputable def ec53842_1252_1_5904 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_5811

@[reducible] noncomputable def ec53842_1252_1_5910 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) ec53842_1252_1_85) :=
  ec53842_1252_1_435 ec53842_1252_1_4813 ec53842_1252_1_1697

@[reducible] noncomputable def ec53842_1252_1_5913 :
    Nat :=
  ec53842_1252_1_5884 (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_5915 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1951035452224365405039452209157621699911154500) ec53842_1252_1_5841

@[reducible] noncomputable def ec53842_1252_1_5920 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 116307449626109512305959039778160291577876) ec53842_1252_1_5856

@[reducible] noncomputable def ec53842_1252_1_5927 :
    Nat :=
  ec53842_1252_1_5887 (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_5928 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec53842_1252_1_5778

@[reducible] noncomputable def ec53842_1252_1_5934 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec53842_1252_1_5867

@[reducible] noncomputable def ec53842_1252_1_5942 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 517201444892498625819050619845012173948) ec53842_1252_1_5842

@[reducible] noncomputable def ec53842_1252_1_5952 :
    Nat :=
  ec53842_1252_1_4168 ec53842_1252_1_3023

@[reducible] noncomputable def ec53842_1252_1_5970 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec53842_1252_1_5822

@[reducible] noncomputable def ec53842_1252_1_5978 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83369143549551913809252967399098625141191480000) ec53842_1252_1_5823

@[reducible] noncomputable def ec53842_1252_1_5987 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec53842_1252_1_5837

@[reducible] noncomputable def ec53842_1252_1_5993 :
    Nat :=
  ec53842_1252_1_5885 (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_6010 :
    Nat :=
  ec53842_1252_1_5743 ec53842_1252_1_204

@[reducible] noncomputable def ec53842_1252_1_6012 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec53842_1252_1_5868

@[reducible] noncomputable def ec53842_1252_1_6014 :
    Nat :=
  ec53842_1252_1_4492 ec53842_1252_1_2612

@[reducible] noncomputable def ec53842_1252_1_6023 :
    Nat :=
  ec53842_1252_1_292 ec53842_1252_1_5829

@[reducible] noncomputable def ec53842_1252_1_6024 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 5190877089862572007098451160275825458709)) ec53842_1252_1_5775

@[reducible] noncomputable def ec53842_1252_1_6032 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 713031679)) ec53842_1252_1_5828

@[reducible] noncomputable def ec53842_1252_1_6045 :
    Nat :=
  Nat.mul (nat_lit 70) ec53842_1252_1_6010

@[reducible] noncomputable def ec53842_1252_1_6046 :
    Nat :=
  ec53842_1252_1_5196 ec53842_1252_1_1887

@[reducible] noncomputable def ec53842_1252_1_6051 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_5904

@[reducible] noncomputable def ec53842_1252_1_6054 :
    Nat :=
  ec53842_1252_1_5190 ec53842_1252_1_2013

@[reducible] noncomputable def ec53842_1252_1_6060 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 116307449626109512305959039778160291577876) ec53842_1252_1_5920

@[reducible] noncomputable def ec53842_1252_1_6066 :
    Nat :=
  ec53842_1252_1_4496 ec53842_1252_1_2833

@[reducible] noncomputable def ec53842_1252_1_6069 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec53842_1252_1_6010

@[reducible] noncomputable def ec53842_1252_1_6074 :
    Nat :=
  ec53842_1252_1_5743 ec53842_1252_1_347

@[reducible] noncomputable def ec53842_1252_1_6075 :
    Nat :=
  Nat.mul (nat_lit 70) ec53842_1252_1_5993

@[reducible] noncomputable def ec53842_1252_1_6076 :
    Nat :=
  ec53842_1252_1_5738 ec53842_1252_1_540

@[reducible] noncomputable def ec53842_1252_1_6078 :
    Nat :=
  ec53842_1252_1_5885 ec53842_1252_1_169

@[reducible] noncomputable def ec53842_1252_1_6081 :
    Nat :=
  Nat.add ec53842_1252_1_3688 ec53842_1252_1_3749

@[reducible] noncomputable def ec53842_1252_1_6082 :
    Nat :=
  ec53842_1252_1_4517 ec53842_1252_1_2805

@[reducible] noncomputable def ec53842_1252_1_6085 :
    Nat :=
  Nat.add ec53842_1252_1_3854 ec53842_1252_1_3519

@[reducible] noncomputable def ec53842_1252_1_6089 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec53842_1252_1_5913

@[reducible] noncomputable def ec53842_1252_1_6092 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1951035452224365405039452209157621699911154500) ec53842_1252_1_5915

@[reducible] noncomputable def ec53842_1252_1_6099 :
    Nat :=
  Nat.mul (nat_lit 70) ec53842_1252_1_5913

@[reducible] noncomputable def ec53842_1252_1_6101 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 872305872233851041640412622529441223911200) ec53842_1252_1_5898

@[reducible] noncomputable def ec53842_1252_1_6106 :
    Nat :=
  Nat.add ec53842_1252_1_4072 ec53842_1252_1_3286

@[reducible] noncomputable def ec53842_1252_1_6108 :
    Nat :=
  ec53842_1252_1_4514 ec53842_1252_1_2868

@[reducible] noncomputable def ec53842_1252_1_6115 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec53842_1252_1_5927

@[reducible] noncomputable def ec53842_1252_1_6126 :
    Nat :=
  ec53842_1252_1_5185 ec53842_1252_1_2047

@[reducible] noncomputable def ec53842_1252_1_6132 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 517201444892498625819050619845012173948) ec53842_1252_1_5942

@[reducible] noncomputable def ec53842_1252_1_6136 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83369143549551913809252967399098625141191480000) ec53842_1252_1_5978

@[reducible] noncomputable def ec53842_1252_1_6138 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec53842_1252_1_5993

@[reducible] noncomputable def ec53842_1252_1_6171 :
    Nat :=
  Nat.add ec53842_1252_1_3915 ec53842_1252_1_3599

@[reducible] noncomputable def ec53842_1252_1_6173 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 116307449626109512305959039778160291577876) ec53842_1252_1_6060

@[reducible] noncomputable def ec53842_1252_1_6178 :
    Nat :=
  Nat.add ec53842_1252_1_3279 ec53842_1252_1_4309

@[reducible] noncomputable def ec53842_1252_1_6185 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_6051

@[reducible] noncomputable def ec53842_1252_1_6188 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 517201444892498625819050619845012173948) ec53842_1252_1_6132

@[reducible] noncomputable def ec53842_1252_1_6202 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83369143549551913809252967399098625141191480000) ec53842_1252_1_6136

@[reducible] noncomputable def ec53842_1252_1_6212 :
    Nat :=
  Nat.add ec53842_1252_1_3242 ec53842_1252_1_4268

@[reducible] noncomputable def ec53842_1252_1_6213 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 872305872233851041640412622529441223911200) ec53842_1252_1_6101

@[reducible] noncomputable def ec53842_1252_1_6220 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1951035452224365405039452209157621699911154500) ec53842_1252_1_6092

@[reducible] noncomputable def ec53842_1252_1_6222 :
    Nat :=
  ec53842_1252_1_5884 ec53842_1252_1_544

@[reducible] noncomputable def ec53842_1252_1_6225 :
    Nat :=
  ec53842_1252_1_3368 ec53842_1252_1_4280

@[reducible] noncomputable def ec53842_1252_1_6226 :
    Nat :=
  ec53842_1252_1_4507 ec53842_1252_1_3083

@[reducible] noncomputable def ec53842_1252_1_6236 :
    Nat :=
  ec53842_1252_1_5737 ec53842_1252_1_674

@[reducible] noncomputable def ec53842_1252_1_6239 :
    Nat :=
  Nat.add ec53842_1252_1_3919 ec53842_1252_1_3686

@[reducible] noncomputable def ec53842_1252_1_6245 :
    Nat :=
  ec53842_1252_1_4325 ec53842_1252_1_3357

@[reducible] noncomputable def ec53842_1252_1_6257 :
    Nat :=
  Nat.add (nat_lit 0) ec53842_1252_1_6078

@[reducible] noncomputable def ec53842_1252_1_6262 :
    Nat :=
  ec53842_1252_1_4330 ec53842_1252_1_3270

@[reducible] noncomputable def ec53842_1252_1_6264 :
    Nat :=
  ec53842_1252_1_4326 ec53842_1252_1_3270

@[reducible] noncomputable def ec53842_1252_1_6265 :
    Nat :=
  Nat.add (nat_lit 0) ec53842_1252_1_6074

@[reducible] noncomputable def ec53842_1252_1_6290 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_6188

@[reducible] noncomputable def ec53842_1252_1_6302 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_6188

@[reducible] noncomputable def ec53842_1252_1_6308 :
    Nat :=
  ec53842_1252_1_5887 ec53842_1252_1_809

@[reducible] noncomputable def ec53842_1252_1_6309 :
    Nat :=
  Nat.add (nat_lit 0) ec53842_1252_1_6222

@[reducible] noncomputable def ec53842_1252_1_6313 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83369143549551913809252967399098625141191480000) ec53842_1252_1_6202

@[reducible] noncomputable def ec53842_1252_1_6317 :
    Nat :=
  ec53842_1252_1_4326 ec53842_1252_1_3428

@[reducible] noncomputable def ec53842_1252_1_6320 :
    Nat :=
  Nat.add ec53842_1252_1_3224 ec53842_1252_1_4418

@[reducible] noncomputable def ec53842_1252_1_6333 :
    Nat :=
  ec53842_1252_1_4496 ec53842_1252_1_3250

@[reducible] noncomputable def ec53842_1252_1_6335 :
    Nat :=
  ec53842_1252_1_4514 ec53842_1252_1_3268

@[reducible] noncomputable def ec53842_1252_1_6337 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 116307449626109512305959039778160291577876) ec53842_1252_1_6173

@[reducible] noncomputable def ec53842_1252_1_6342 :
    Nat :=
  ec53842_1252_1_5750 ec53842_1252_1_1073

@[reducible] noncomputable def ec53842_1252_1_6344 :
    Nat :=
  Nat.mul (nat_lit 100) ec53842_1252_1_6236

@[reducible] noncomputable def ec53842_1252_1_6347 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_6185

@[reducible] noncomputable def ec53842_1252_1_6351 :
    Nat :=
  ec53842_1252_1_6302 (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_6359 :
    Nat :=
  ec53842_1252_1_5742 ec53842_1252_1_1068

@[reducible] noncomputable def ec53842_1252_1_6364 :
    Nat :=
  Nat.add ec53842_1252_1_3634 ec53842_1252_1_4142

@[reducible] noncomputable def ec53842_1252_1_6365 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 872305872233851041640412622529441223911200) ec53842_1252_1_6213

@[reducible] noncomputable def ec53842_1252_1_6369 :
    Nat :=
  ec53842_1252_1_5773 ec53842_1252_1_1059

@[reducible] noncomputable def ec53842_1252_1_6371 :
    Nat :=
  ec53842_1252_1_4150 ec53842_1252_1_3726

@[reducible] noncomputable def ec53842_1252_1_6374 :
    Nat :=
  ec53842_1252_1_5180 ec53842_1252_1_2505

@[reducible] noncomputable def ec53842_1252_1_6381 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1951035452224365405039452209157621699911154500) ec53842_1252_1_6220

@[reducible] noncomputable def ec53842_1252_1_6382 :
    Nat :=
  ec53842_1252_1_4507 ec53842_1252_1_3250

@[reducible] noncomputable def ec53842_1252_1_6385 :
    Nat :=
  ec53842_1252_1_5330 ec53842_1252_1_2160

@[reducible] noncomputable def ec53842_1252_1_6387 :
    Nat :=
  ec53842_1252_1_5194 ec53842_1252_1_2370

@[reducible] noncomputable def ec53842_1252_1_6397 :
    Nat :=
  ec53842_1252_1_5759 ec53842_1252_1_1156

@[reducible] noncomputable def ec53842_1252_1_6406 :
    Nat :=
  ec53842_1252_1_81 ec53842_1252_1_6212

@[reducible] noncomputable def ec53842_1252_1_6409 :
    Nat → Nat :=
  Nat.add ec53842_1252_1_6335

@[reducible] noncomputable def ec53842_1252_1_6415 :
    Nat :=
  ec53842_1252_1_176 ec53842_1252_1_6239

@[reducible] noncomputable def ec53842_1252_1_6417 :
    Nat :=
  ec53842_1252_1_48 ec53842_1252_1_6257

@[reducible] noncomputable def ec53842_1252_1_6421 :
    Nat :=
  ec53842_1252_1_81 ec53842_1252_1_6225

@[reducible] noncomputable def ec53842_1252_1_6422 :
    Nat :=
  ec53842_1252_1_238 ec53842_1252_1_6171

@[reducible] noncomputable def ec53842_1252_1_6423 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 19660899)) ec53842_1252_1_6265

@[reducible] noncomputable def ec53842_1252_1_6425 :
    Nat :=
  ec53842_1252_1_81 ec53842_1252_1_6178

@[reducible] noncomputable def ec53842_1252_1_6434 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_6347

@[reducible] noncomputable def ec53842_1252_1_6440 :
    Nat :=
  ec53842_1252_1_5173 ec53842_1252_1_2664

@[reducible] noncomputable def ec53842_1252_1_6445 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83369143549551913809252967399098625141191480000) ec53842_1252_1_6313

@[reducible] noncomputable def ec53842_1252_1_6451 :
    Nat :=
  ec53842_1252_1_5185 ec53842_1252_1_2665

@[reducible] noncomputable def ec53842_1252_1_6452 :
    Nat :=
  ec53842_1252_1_5753 ec53842_1252_1_1746

@[reducible] noncomputable def ec53842_1252_1_6454 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1951035452224365405039452209157621699911154500) ec53842_1252_1_6381

@[reducible] noncomputable def ec53842_1252_1_6464 :
    Nat :=
  ec53842_1252_1_5760 ec53842_1252_1_1757

@[reducible] noncomputable def ec53842_1252_1_6465 :
    Nat :=
  Nat.add (nat_lit 0) ec53842_1252_1_6351

@[reducible] noncomputable def ec53842_1252_1_6467 :
    Nat :=
  ec53842_1252_1_5773 ec53842_1252_1_1757

@[reducible] noncomputable def ec53842_1252_1_6475 :
    Nat :=
  ec53842_1252_1_5743 ec53842_1252_1_1645

@[reducible] noncomputable def ec53842_1252_1_6484 :
    Nat :=
  ec53842_1252_1_5196 ec53842_1252_1_2617

@[reducible] noncomputable def ec53842_1252_1_6498 :
    Nat :=
  ec53842_1252_1_5180 ec53842_1252_1_2664

@[reducible] noncomputable def ec53842_1252_1_6502 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 872305872233851041640412622529441223911200) ec53842_1252_1_6365

@[reducible] noncomputable def ec53842_1252_1_6507 :
    Nat :=
  ec53842_1252_1_5878 ec53842_1252_1_1126

@[reducible] noncomputable def ec53842_1252_1_6509 :
    Nat :=
  ec53842_1252_1_5889 ec53842_1252_1_1295

@[reducible] noncomputable def ec53842_1252_1_6510 :
    Nat :=
  ec53842_1252_1_4326 ec53842_1252_1_3650

@[reducible] noncomputable def ec53842_1252_1_6515 :
    Nat :=
  ec53842_1252_1_5742 ec53842_1252_1_1603

@[reducible] noncomputable def ec53842_1252_1_6516 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 116307449626109512305959039778160291577876) ec53842_1252_1_6337

@[reducible] noncomputable def ec53842_1252_1_6520 :
    Nat :=
  ec53842_1252_1_4496 ec53842_1252_1_3389

@[reducible] noncomputable def ec53842_1252_1_6523 :
    Nat :=
  ec53842_1252_1_4325 ec53842_1252_1_3745

@[reducible] noncomputable def ec53842_1252_1_6524 :
    Nat :=
  Nat.add ec53842_1252_1_4079 ec53842_1252_1_3880

@[reducible] noncomputable def ec53842_1252_1_6529 :
    Nat → Nat :=
  Nat.add ec53842_1252_1_6515

@[reducible] noncomputable def ec53842_1252_1_6531 :
    Nat :=
  ec53842_1252_1_50 ec53842_1252_1_6309

@[reducible] noncomputable def ec53842_1252_1_6536 :
    (ι : Type) → Fintype ι → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2319450368) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2319450368) ec53842_1252_1_417) :=
  fun (ι : Type) (ec_h0 : Fintype ι) ↦ ec53842_1252_1_726 (ec53842_1252_1_4530 ι ec_h0) ec53842_1252_1_2727

@[reducible] noncomputable def ec53842_1252_1_6538 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 5898239)) ec53842_1252_1_6320

@[reducible] noncomputable def ec53842_1252_1_6541 :
    Nat :=
  ec53842_1252_1_37 ec53842_1252_1_6371

@[reducible] noncomputable def ec53842_1252_1_6543 :
    Nat :=
  Nat.mul (nat_lit 100) ec53842_1252_1_6507

@[reducible] noncomputable def ec53842_1252_1_6546 :
    Nat :=
  Nat.mul (nat_lit 100) ec53842_1252_1_6509

@[reducible] noncomputable def ec53842_1252_1_6547 :
    Nat :=
  Nat.add ec53842_1252_1_4282 ec53842_1252_1_3857

@[reducible] noncomputable def ec53842_1252_1_6549 :
    Nat :=
  ec53842_1252_1_5759 ec53842_1252_1_1843

@[reducible] noncomputable def ec53842_1252_1_6550 :
    Nat :=
  ec53842_1252_1_6290 ec53842_1252_1_413

@[reducible] noncomputable def ec53842_1252_1_6551 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2176066475306332514589087402400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2176066475306332514589087402400) ec53842_1252_1_477) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2176066475306332514589087402400) ec53842_1252_1_477 ec53842_1252_1_3009 ec53842_1252_1_4489

@[reducible] noncomputable def ec53842_1252_1_6554 :
    Nat :=
  ec53842_1252_1_5760 ec53842_1252_1_1911

@[reducible] noncomputable def ec53842_1252_1_6563 :
    Nat :=
  ec53842_1252_1_4496 ec53842_1252_1_3601

@[reducible] noncomputable def ec53842_1252_1_6564 :
    Nat :=
  ec53842_1252_1_5737 ec53842_1252_1_1889

@[reducible] noncomputable def ec53842_1252_1_6565 :
    Nat :=
  ec53842_1252_1_4498 ec53842_1252_1_3671

@[reducible] noncomputable def ec53842_1252_1_6570 :
    Nat :=
  Nat.add ec53842_1252_1_3628 ec53842_1252_1_4424

@[reducible] noncomputable def ec53842_1252_1_6573 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83369143549551913809252967399098625141191480000) ec53842_1252_1_6445

@[reducible] noncomputable def ec53842_1252_1_6596 :
    Nat :=
  ec53842_1252_1_5763 ec53842_1252_1_1833

@[reducible] noncomputable def ec53842_1252_1_6599 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1951035452224365405039452209157621699911154500) ec53842_1252_1_6454

@[reducible] noncomputable def ec53842_1252_1_6600 :
    Nat :=
  ec53842_1252_1_5738 ec53842_1252_1_1994

@[reducible] noncomputable def ec53842_1252_1_6602 :
    Nat :=
  Nat.add ec53842_1252_1_4522 ec53842_1252_1_3495

@[reducible] noncomputable def ec53842_1252_1_6608 :
    Nat :=
  ec53842_1252_1_4497 ec53842_1252_1_3731

@[reducible] noncomputable def ec53842_1252_1_6609 :
    Nat :=
  Nat.mul (nat_lit 65536) ec53842_1252_1_6464

@[reducible] noncomputable def ec53842_1252_1_6612 :
    Nat :=
  ec53842_1252_1_5774 ec53842_1252_1_1857

@[reducible] noncomputable def ec53842_1252_1_6614 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 116307449626109512305959039778160291577876) ec53842_1252_1_6516

@[reducible] noncomputable def ec53842_1252_1_6617 :
    Nat :=
  ec53842_1252_1_4329 ec53842_1252_1_3945

@[reducible] noncomputable def ec53842_1252_1_6619 :
    Nat :=
  ec53842_1252_1_4675 ec53842_1252_1_3493

@[reducible] noncomputable def ec53842_1252_1_6621 :
    Nat :=
  Nat.mul (nat_lit 65536) ec53842_1252_1_6452

@[reducible] noncomputable def ec53842_1252_1_6624 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 872305872233851041640412622529441223911200) ec53842_1252_1_6502

@[reducible] noncomputable def ec53842_1252_1_6630 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_6434

@[reducible] noncomputable def ec53842_1252_1_6636 :
    Nat :=
  Nat.add ec53842_1252_1_3894 ec53842_1252_1_4323

@[reducible] noncomputable def ec53842_1252_1_6641 :
    Nat :=
  Nat.add ec53842_1252_1_4260 ec53842_1252_1_3910

@[reducible] noncomputable def ec53842_1252_1_6642 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_6614

@[reducible] noncomputable def ec53842_1252_1_6644 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 129300361223124656335602868209844219104)) ec53842_1252_1_6465

@[reducible] noncomputable def ec53842_1252_1_6646 :
    Nat → Nat :=
  Nat.add ec53842_1252_1_6617

@[reducible] noncomputable def ec53842_1252_1_6648 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_6614

@[reducible] noncomputable def ec53842_1252_1_6650 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 168363582464) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 168363582464) ec53842_1252_1_444) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 168363582464) ec53842_1252_1_444 ec53842_1252_1_4813 ec53842_1252_1_2728

@[reducible] noncomputable def ec53842_1252_1_6652 :
    (ι : Type) → Fintype ι → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) ec53842_1252_1_85) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C : Nat) ↦ ec53842_1252_1_435 (ec53842_1252_1_5626 ι ec_h0 C) ec53842_1252_1_1697

@[reducible] noncomputable def ec53842_1252_1_6656 :
    (ι : Type) → Fintype ι → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) ec53842_1252_1_85) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c : Nat) ↦ ec53842_1252_1_435 (ec53842_1252_1_5645 ι ec_h0 C c) ec53842_1252_1_1697

@[reducible] noncomputable def ec53842_1252_1_6657 :
    Nat :=
  ec53842_1252_1_5190 ec53842_1252_1_2961

@[reducible] noncomputable def ec53842_1252_1_6659 :
    Nat :=
  ec53842_1252_1_3575 ec53842_1252_1_4773

@[reducible] noncomputable def ec53842_1252_1_6662 :
    Nat :=
  ec53842_1252_1_5180 ec53842_1252_1_3006

@[reducible] noncomputable def ec53842_1252_1_6664 :
    Nat :=
  Nat.add ec53842_1252_1_4801 ec53842_1252_1_3520

@[reducible] noncomputable def ec53842_1252_1_6666 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 872305872233851041640412622529441223911200) ec53842_1252_1_6624

@[reducible] noncomputable def ec53842_1252_1_6670 :
    Nat :=
  ec53842_1252_1_4514 ec53842_1252_1_3835

@[reducible] noncomputable def ec53842_1252_1_6671 :
    Nat :=
  Nat.mul (nat_lit 65536) ec53842_1252_1_6596

@[reducible] noncomputable def ec53842_1252_1_6675 :
    Nat :=
  ec53842_1252_1_5882 ec53842_1252_1_1991

@[reducible] noncomputable def ec53842_1252_1_6677 :
    Nat :=
  ec53842_1252_1_5887 ec53842_1252_1_1991

@[reducible] noncomputable def ec53842_1252_1_6680 :
    Nat :=
  ec53842_1252_1_5742 ec53842_1252_1_2141

@[reducible] noncomputable def ec53842_1252_1_6690 :
    Nat :=
  ec53842_1252_1_5318 ec53842_1252_1_2855

@[reducible] noncomputable def ec53842_1252_1_6695 :
    Nat :=
  Nat.add ec53842_1252_1_3548 ec53842_1252_1_4783

@[reducible] noncomputable def ec53842_1252_1_6696 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1951035452224365405039452209157621699911154500) ec53842_1252_1_6599

@[reducible] noncomputable def ec53842_1252_1_6700 :
    Nat :=
  Nat.mul (nat_lit 65536) ec53842_1252_1_6564

@[reducible] noncomputable def ec53842_1252_1_6701 :
    Nat :=
  ec53842_1252_1_6642 (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_6703 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83369143549551913809252967399098625141191480000) ec53842_1252_1_6573

@[reducible] noncomputable def ec53842_1252_1_6708 :
    Nat :=
  Nat.mul (nat_lit 65536) ec53842_1252_1_6600

@[reducible] noncomputable def ec53842_1252_1_6711 :
    Nat :=
  ec53842_1252_1_4684 ec53842_1252_1_3672

@[reducible] noncomputable def ec53842_1252_1_6713 :
    Nat :=
  Nat.mul (nat_lit 65536) ec53842_1252_1_6554

@[reducible] noncomputable def ec53842_1252_1_6725 :
    Nat :=
  ec53842_1252_1_4678 ec53842_1252_1_3618

@[reducible] noncomputable def ec53842_1252_1_6728 :
    Nat :=
  ec53842_1252_1_5173 ec53842_1252_1_3006

@[reducible] noncomputable def ec53842_1252_1_6731 :
    Nat :=
  ec53842_1252_1_5198 ec53842_1252_1_3074

@[reducible] noncomputable def ec53842_1252_1_6736 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_6630

@[reducible] noncomputable def ec53842_1252_1_6744 :
    Nat :=
  Nat.add ec53842_1252_1_4784 ec53842_1252_1_3446

@[reducible] noncomputable def ec53842_1252_1_6752 :
    Nat :=
  ec53842_1252_1_4495 ec53842_1252_1_3879

@[reducible] noncomputable def ec53842_1252_1_6753 :
    Nat :=
  ec53842_1252_1_4329 ec53842_1252_1_4123

@[reducible] noncomputable def ec53842_1252_1_6755 :
    Nat :=
  ec53842_1252_1_5884 ec53842_1252_1_2023

@[reducible] noncomputable def ec53842_1252_1_6760 :
    Nat :=
  ec53842_1252_1_81 ec53842_1252_1_6641

@[reducible] noncomputable def ec53842_1252_1_6762 :
    Nat :=
  ec53842_1252_1_292 ec53842_1252_1_6570

@[reducible] noncomputable def ec53842_1252_1_6765 :
    Nat :=
  ec53842_1252_1_81 ec53842_1252_1_6547

@[reducible] noncomputable def ec53842_1252_1_6778 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83369143549551913809252967399098625141191480000) ec53842_1252_1_6703

@[reducible] noncomputable def ec53842_1252_1_6786 :
    Nat :=
  ec53842_1252_1_4492 ec53842_1252_1_4113

@[reducible] noncomputable def ec53842_1252_1_6787 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec53842_1252_1_6701

@[reducible] noncomputable def ec53842_1252_1_6791 :
    Nat :=
  ec53842_1252_1_5768 ec53842_1252_1_2535

@[reducible] noncomputable def ec53842_1252_1_6797 :
    Nat :=
  Nat.mul (nat_lit 65536) ec53842_1252_1_6675

@[reducible] noncomputable def ec53842_1252_1_6800 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 872305872233851041640412622529441223911200) ec53842_1252_1_6666

@[reducible] noncomputable def ec53842_1252_1_6802 :
    Nat :=
  Nat.add ec53842_1252_1_4245 ec53842_1252_1_4189

@[reducible] noncomputable def ec53842_1252_1_6807 :
    Nat :=
  ec53842_1252_1_5882 ec53842_1252_1_2247

@[reducible] noncomputable def ec53842_1252_1_6808 :
    Nat :=
  Nat.mul (nat_lit 65536) ec53842_1252_1_6728

@[reducible] noncomputable def ec53842_1252_1_6814 :
    Nat :=
  Nat.add ec53842_1252_1_4018 ec53842_1252_1_4383

@[reducible] noncomputable def ec53842_1252_1_6817 :
    Nat :=
  Nat.add ec53842_1252_1_4640 ec53842_1252_1_3921

@[reducible] noncomputable def ec53842_1252_1_6823 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_6736

@[reducible] noncomputable def ec53842_1252_1_6824 :
    Nat :=
  Nat.add ec53842_1252_1_3980 ec53842_1252_1_4499

@[reducible] noncomputable def ec53842_1252_1_6827 :
    Nat :=
  ec53842_1252_1_5330 ec53842_1252_1_2950

@[reducible] noncomputable def ec53842_1252_1_6831 :
    Nat :=
  ec53842_1252_1_5885 ec53842_1252_1_2163

@[reducible] noncomputable def ec53842_1252_1_6837 :
    Nat :=
  Nat.add ec53842_1252_1_5011 ec53842_1252_1_3419

@[reducible] noncomputable def ec53842_1252_1_6842 :
    Nat :=
  ec53842_1252_1_5176 ec53842_1252_1_3296

@[reducible] noncomputable def ec53842_1252_1_6845 :
    Nat :=
  ec53842_1252_1_4876 ec53842_1252_1_3639

@[reducible] noncomputable def ec53842_1252_1_6848 :
    Nat :=
  ec53842_1252_1_5878 ec53842_1252_1_2315

@[reducible] noncomputable def ec53842_1252_1_6851 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1951035452224365405039452209157621699911154500) ec53842_1252_1_6696

@[reducible] noncomputable def ec53842_1252_1_6855 :
    Nat :=
  ec53842_1252_1_5774 ec53842_1252_1_2535

@[reducible] noncomputable def ec53842_1252_1_6857 :
    Nat :=
  ec53842_1252_1_6642 ec53842_1252_1_277

@[reducible] noncomputable def ec53842_1252_1_6862 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_6800

@[reducible] noncomputable def ec53842_1252_1_6863 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 4503599627304959)) ec53842_1252_1_6695

@[reducible] noncomputable def ec53842_1252_1_6868 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12582916) ec53842_1252_1_346) :=
  ec53842_1252_1_791 ec53842_1252_1_3781 ec53842_1252_1_4299

@[reducible] noncomputable def ec53842_1252_1_6873 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_6800

@[reducible] noncomputable def ec53842_1252_1_6876 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) ec53842_1252_1_85) :=
  ec53842_1252_1_435 ec53842_1252_1_5881 ec53842_1252_1_1697

@[reducible] noncomputable def ec53842_1252_1_6877 :
    Nat :=
  ec53842_1252_1_104 ec53842_1252_1_6659

@[reducible] noncomputable def ec53842_1252_1_6879 :
    Nat :=
  ec53842_1252_1_15 ec53842_1252_1_6744

@[reducible] noncomputable def ec53842_1252_1_6884 :
    Nat :=
  ec53842_1252_1_4684 ec53842_1252_1_4108

@[reducible] noncomputable def ec53842_1252_1_6892 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_6823

@[reducible] noncomputable def ec53842_1252_1_6893 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1951035452224365405039452209157621699911154500) ec53842_1252_1_6851

@[reducible] noncomputable def ec53842_1252_1_6900 :
    Nat :=
  ec53842_1252_1_4517 ec53842_1252_1_4251

@[reducible] noncomputable def ec53842_1252_1_6903 :
    Nat :=
  Nat.mul (nat_lit 1) ec53842_1252_1_6857

@[reducible] noncomputable def ec53842_1252_1_6906 :
    Nat :=
  ec53842_1252_1_5045 ec53842_1252_1_3646

@[reducible] noncomputable def ec53842_1252_1_6912 :
    Nat :=
  ec53842_1252_1_4497 ec53842_1252_1_4276

@[reducible] noncomputable def ec53842_1252_1_6914 :
    Nat :=
  Nat.add ec53842_1252_1_4891 ec53842_1252_1_3602

@[reducible] noncomputable def ec53842_1252_1_6916 :
    Nat :=
  ec53842_1252_1_5173 ec53842_1252_1_3408

@[reducible] noncomputable def ec53842_1252_1_6923 :
    Nat :=
  Nat.add ec53842_1252_1_4747 ec53842_1252_1_3868

@[reducible] noncomputable def ec53842_1252_1_6931 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83369143549551913809252967399098625141191480000) ec53842_1252_1_6778

@[reducible] noncomputable def ec53842_1252_1_6932 :
    Nat :=
  Nat.add ec53842_1252_1_4451 ec53842_1252_1_4250

@[reducible] noncomputable def ec53842_1252_1_6933 :
    Nat :=
  Nat.mul (nat_lit 65536) ec53842_1252_1_6791

@[reducible] noncomputable def ec53842_1252_1_6935 :
    Nat :=
  Nat.add ec53842_1252_1_4321 ec53842_1252_1_4370

@[reducible] noncomputable def ec53842_1252_1_6948 :
    Nat :=
  ec53842_1252_1_5889 ec53842_1252_1_2466

@[reducible] noncomputable def ec53842_1252_1_6949 :
    Nat :=
  ec53842_1252_1_6642 ec53842_1252_1_418

@[reducible] noncomputable def ec53842_1252_1_6950 :
    Nat :=
  Nat.add ec53842_1252_1_3847 ec53842_1252_1_4716

@[reducible] noncomputable def ec53842_1252_1_6954 :
    Nat :=
  ec53842_1252_1_4496 ec53842_1252_1_4226

@[reducible] noncomputable def ec53842_1252_1_6957 :
    Nat :=
  ec53842_1252_1_5198 ec53842_1252_1_3533

@[reducible] noncomputable def ec53842_1252_1_6960 :
    Nat :=
  Nat.mul (nat_lit 65536) ec53842_1252_1_6827

@[reducible] noncomputable def ec53842_1252_1_6961 :
    Nat :=
  ec53842_1252_1_4678 ec53842_1252_1_4075

@[reducible] noncomputable def ec53842_1252_1_6968 :
    Nat :=
  Nat.mul (nat_lit 65536) ec53842_1252_1_6807

@[reducible] noncomputable def ec53842_1252_1_6970 :
    Nat :=
  Nat.mul (nat_lit 65536) ec53842_1252_1_6848

@[reducible] noncomputable def ec53842_1252_1_6971 :
    Nat :=
  Nat.add ec53842_1252_1_5010 ec53842_1252_1_3638

@[reducible] noncomputable def ec53842_1252_1_6978 :
    Nat :=
  ec53842_1252_1_6873 (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_6979 :
    Nat :=
  ec53842_1252_1_5768 ec53842_1252_1_2589

@[reducible] noncomputable def ec53842_1252_1_6988 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_6931

@[reducible] noncomputable def ec53842_1252_1_6992 :
    Nat :=
  ec53842_1252_1_249 ec53842_1252_1_6817

@[reducible] noncomputable def ec53842_1252_1_6993 :
    Nat :=
  ec53842_1252_1_81 ec53842_1252_1_6802

@[reducible] noncomputable def ec53842_1252_1_6994 :
    Nat :=
  ec53842_1252_1_188 ec53842_1252_1_6845

@[reducible] noncomputable def ec53842_1252_1_6997 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_6931

@[reducible] noncomputable def ec53842_1252_1_7003 :
    Nat :=
  Nat.mul (nat_lit 65536) ec53842_1252_1_6916

@[reducible] noncomputable def ec53842_1252_1_7011 :
    Nat :=
  ec53842_1252_1_6862 ec53842_1252_1_35

@[reducible] noncomputable def ec53842_1252_1_7012 :
    Nat :=
  ec53842_1252_1_5173 ec53842_1252_1_3735

@[reducible] noncomputable def ec53842_1252_1_7021 :
    Nat :=
  ec53842_1252_1_5170 ec53842_1252_1_3674

@[reducible] noncomputable def ec53842_1252_1_7023 :
    Nat :=
  ec53842_1252_1_5176 ec53842_1252_1_3729

@[reducible] noncomputable def ec53842_1252_1_7029 :
    Nat :=
  ec53842_1252_1_6988 (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_7037 :
    Nat :=
  Nat.add ec53842_1252_1_4895 ec53842_1252_1_3934

@[reducible] noncomputable def ec53842_1252_1_7045 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_6892

@[reducible] noncomputable def ec53842_1252_1_7048 :
    Nat :=
  Nat.add ec53842_1252_1_3724 ec53842_1252_1_5093

@[reducible] noncomputable def ec53842_1252_1_7051 :
    Nat :=
  Nat.mul (nat_lit 2) ec53842_1252_1_6912

@[reducible] noncomputable def ec53842_1252_1_7057 :
    Nat :=
  ec53842_1252_1_4673 ec53842_1252_1_4295

@[reducible] noncomputable def ec53842_1252_1_7060 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec53842_1252_1_6978

@[reducible] noncomputable def ec53842_1252_1_7065 :
    Nat :=
  Nat.add ec53842_1252_1_4388 ec53842_1252_1_4343

@[reducible] noncomputable def ec53842_1252_1_7080 :
    Nat :=
  ec53842_1252_1_5184 ec53842_1252_1_3661

@[reducible] noncomputable def ec53842_1252_1_7083 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1951035452224365405039452209157621699911154500) ec53842_1252_1_6893

@[reducible] noncomputable def ec53842_1252_1_7088 :
    Nat :=
  Nat.mul (nat_lit 65536) ec53842_1252_1_6948

@[reducible] noncomputable def ec53842_1252_1_7089 :
    Nat :=
  Nat.mul (nat_lit 65536) ec53842_1252_1_6979

@[reducible] noncomputable def ec53842_1252_1_7099 :
    Nat :=
  ec53842_1252_1_6642 ec53842_1252_1_714

@[reducible] noncomputable def ec53842_1252_1_7110 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_7083

@[reducible] noncomputable def ec53842_1252_1_7113 :
    Nat :=
  ec53842_1252_1_234 ec53842_1252_1_6950

@[reducible] noncomputable def ec53842_1252_1_7119 :
    Nat :=
  ec53842_1252_1_176 ec53842_1252_1_6932

@[reducible] noncomputable def ec53842_1252_1_7123 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_7083

@[reducible] noncomputable def ec53842_1252_1_7128 :
    Nat :=
  ec53842_1252_1_109 ec53842_1252_1_6906

@[reducible] noncomputable def ec53842_1252_1_7143 :
    Nat :=
  Nat.add ec53842_1252_1_4651 ec53842_1252_1_4476

@[reducible] noncomputable def ec53842_1252_1_7144 :
    Nat :=
  ec53842_1252_1_6988 ec53842_1252_1_105

@[reducible] noncomputable def ec53842_1252_1_7146 :
    Nat :=
  Nat.add ec53842_1252_1_4958 ec53842_1252_1_4016

@[reducible] noncomputable def ec53842_1252_1_7155 :
    Nat :=
  Nat.mul (nat_lit 65536) ec53842_1252_1_7023

@[reducible] noncomputable def ec53842_1252_1_7170 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec53842_1252_1_7029

@[reducible] noncomputable def ec53842_1252_1_7171 :
    Nat :=
  Nat.add ec53842_1252_1_4657 ec53842_1252_1_4437

@[reducible] noncomputable def ec53842_1252_1_7173 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_7045

@[reducible] noncomputable def ec53842_1252_1_7181 :
    Nat :=
  ec53842_1252_1_5180 ec53842_1252_1_3807

@[reducible] noncomputable def ec53842_1252_1_7183 :
    Nat :=
  Nat.add ec53842_1252_1_3802 ec53842_1252_1_5159

@[reducible] noncomputable def ec53842_1252_1_7193 :
    Nat :=
  Nat.mul (nat_lit 65536) ec53842_1252_1_7057

@[reducible] noncomputable def ec53842_1252_1_7195 :
    Nat :=
  ec53842_1252_1_7123 (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_7198 :
    Nat :=
  Nat.add ec53842_1252_1_3644 ec53842_1252_1_5295

@[reducible] noncomputable def ec53842_1252_1_7203 :
    Nat :=
  ec53842_1252_1_6642 ec53842_1252_1_1237

@[reducible] noncomputable def ec53842_1252_1_7207 :
    Nat :=
  Nat.add ec53842_1252_1_3695 ec53842_1252_1_5284

@[reducible] noncomputable def ec53842_1252_1_7209 :
    Nat :=
  ec53842_1252_1_5318 ec53842_1252_1_3647

@[reducible] noncomputable def ec53842_1252_1_7219 :
    Nat :=
  Nat.mul (nat_lit 65536) ec53842_1252_1_7012

@[reducible] noncomputable def ec53842_1252_1_7223 :
    Nat :=
  ec53842_1252_1_61 ec53842_1252_1_7037

@[reducible] noncomputable def ec53842_1252_1_7228 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 71434239999)) ec53842_1252_1_7048

@[reducible] noncomputable def ec53842_1252_1_7249 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12582916) ec53842_1252_1_346) :=
  fun (c : Nat) ↦ ec53842_1252_1_791 (ec53842_1252_1_4353 c) ec53842_1252_1_4299

@[reducible] noncomputable def ec53842_1252_1_7269 :
    Nat :=
  Nat.add ec53842_1252_1_4856 ec53842_1252_1_4448

@[reducible] noncomputable def ec53842_1252_1_7282 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12582916) ec53842_1252_1_346) :=
  fun (S : Nat) ↦ ec53842_1252_1_791 (ec53842_1252_1_4475 S) ec53842_1252_1_4299

@[reducible] noncomputable def ec53842_1252_1_7289 :
    Nat :=
  ec53842_1252_1_6997 ec53842_1252_1_367

@[reducible] noncomputable def ec53842_1252_1_7291 :
    Nat :=
  ec53842_1252_1_6648 ec53842_1252_1_1435

@[reducible] noncomputable def ec53842_1252_1_7298 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_7173

@[reducible] noncomputable def ec53842_1252_1_7299 :
    Nat :=
  ec53842_1252_1_6873 ec53842_1252_1_655

@[reducible] noncomputable def ec53842_1252_1_7302 :
    Nat :=
  ec53842_1252_1_4876 ec53842_1252_1_4490

@[reducible] noncomputable def ec53842_1252_1_7322 :
    Nat :=
  ec53842_1252_1_6290 ec53842_1252_1_2496

@[reducible] noncomputable def ec53842_1252_1_7324 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec53842_1252_1_7195

@[reducible] noncomputable def ec53842_1252_1_7329 :
    Nat :=
  ec53842_1252_1_320 ec53842_1252_1_7146

@[reducible] noncomputable def ec53842_1252_1_7332 :
    Nat :=
  ec53842_1252_1_1 ec53842_1252_1_7198

@[reducible] noncomputable def ec53842_1252_1_7333 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 58982399999)) ec53842_1252_1_7207

@[reducible] noncomputable def ec53842_1252_1_7335 :
    Nat → Nat :=
  Nat.add ec53842_1252_1_7289

@[reducible] noncomputable def ec53842_1252_1_7342 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 64946175999)) ec53842_1252_1_7183

@[reducible] noncomputable def ec53842_1252_1_7345 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_7298

@[reducible] noncomputable def ec53842_1252_1_7349 :
    Nat :=
  ec53842_1252_1_5194 ec53842_1252_1_4231

@[reducible] noncomputable def ec53842_1252_1_7360 :
    Nat :=
  ec53842_1252_1_6290 ec53842_1252_1_2682

@[reducible] noncomputable def ec53842_1252_1_7364 :
    Nat :=
  Nat.add ec53842_1252_1_6085 ec53842_1252_1_2902

@[reducible] noncomputable def ec53842_1252_1_7372 :
    Nat :=
  Nat.mul (nat_lit 1) ec53842_1252_1_7299

@[reducible] noncomputable def ec53842_1252_1_7377 :
    Nat :=
  ec53842_1252_1_6997 ec53842_1252_1_727

@[reducible] noncomputable def ec53842_1252_1_7381 :
    Nat :=
  ec53842_1252_1_5045 ec53842_1252_1_4341

@[reducible] noncomputable def ec53842_1252_1_7401 :
    Nat :=
  ec53842_1252_1_5190 ec53842_1252_1_4231

@[reducible] noncomputable def ec53842_1252_1_7404 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) ec53842_1252_1_85) :=
  fun (c : Nat) ↦ ec53842_1252_1_435 (ec53842_1252_1_6461 c) ec53842_1252_1_1697

@[reducible] noncomputable def ec53842_1252_1_7414 :
    (ι : Type) → Fintype ι → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12582916) ec53842_1252_1_346) :=
  fun (ι : Type) (ec_h0 : Fintype ι) ↦ ec53842_1252_1_791 (ec53842_1252_1_4553 ι ec_h0) ec53842_1252_1_4299

@[reducible] noncomputable def ec53842_1252_1_7419 :
    Nat :=
  Nat.mul (nat_lit 595) ec53842_1252_1_7299

@[reducible] noncomputable def ec53842_1252_1_7424 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12582916) ec53842_1252_1_346) :=
  fun (c : Nat) ↦ ec53842_1252_1_791 (ec53842_1252_1_4661 c) ec53842_1252_1_4299

@[reducible] noncomputable def ec53842_1252_1_7425 :
    Nat :=
  Nat.add ec53842_1252_1_4743 ec53842_1252_1_4663

@[reducible] noncomputable def ec53842_1252_1_7430 :
    Nat :=
  ec53842_1252_1_188 ec53842_1252_1_7302

@[reducible] noncomputable def ec53842_1252_1_7451 :
    Nat :=
  Nat.add ec53842_1252_1_4749 ec53842_1252_1_4840

@[reducible] noncomputable def ec53842_1252_1_7470 :
    Nat :=
  Nat.add ec53842_1252_1_4903 ec53842_1252_1_4599

@[reducible] noncomputable def ec53842_1252_1_7475 :
    Nat :=
  Nat.add ec53842_1252_1_5402 ec53842_1252_1_4137

@[reducible] noncomputable def ec53842_1252_1_7476 :
    Nat :=
  ec53842_1252_1_6997 ec53842_1252_1_1005

@[reducible] noncomputable def ec53842_1252_1_7484 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_7345

@[reducible] noncomputable def ec53842_1252_1_7500 :
    Nat :=
  Nat.add ec53842_1252_1_5013 ec53842_1252_1_4637

@[reducible] noncomputable def ec53842_1252_1_7518 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 148) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 148) ec53842_1252_1_805) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 148) ec53842_1252_1_805 ec53842_1252_1_3009 ec53842_1252_1_5589

@[reducible] noncomputable def ec53842_1252_1_7522 :
    Nat :=
  ec53842_1252_1_109 ec53842_1252_1_7381

@[reducible] noncomputable def ec53842_1252_1_7527 :
    Nat :=
  ec53842_1252_1_104 ec53842_1252_1_7364

@[reducible] noncomputable def ec53842_1252_1_7531 :
    Nat :=
  Nat.mul (nat_lit 16) ec53842_1252_1_7476

@[reducible] noncomputable def ec53842_1252_1_7550 :
    Nat :=
  ec53842_1252_1_5181 ec53842_1252_1_4546

@[reducible] noncomputable def ec53842_1252_1_7552 :
    Nat :=
  Nat.add ec53842_1252_1_4596 ec53842_1252_1_5153

@[reducible] noncomputable def ec53842_1252_1_7565 :
    Nat :=
  Nat.add ec53842_1252_1_4898 ec53842_1252_1_4780

@[reducible] noncomputable def ec53842_1252_1_7572 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_7484

@[reducible] noncomputable def ec53842_1252_1_7595 :
    Nat :=
  Nat.add ec53842_1252_1_4717 ec53842_1252_1_4932

@[reducible] noncomputable def ec53842_1252_1_7596 :
    Nat :=
  Nat.add ec53842_1252_1_4014 ec53842_1252_1_5559

@[reducible] noncomputable def ec53842_1252_1_7599 :
    Nat :=
  Nat.add ec53842_1252_1_4608 ec53842_1252_1_5063

@[reducible] noncomputable def ec53842_1252_1_7601 :
    Nat :=
  ec53842_1252_1_5878 ec53842_1252_1_3689

@[reducible] noncomputable def ec53842_1252_1_7603 :
    Nat :=
  ec53842_1252_1_249 ec53842_1252_1_7500

@[reducible] noncomputable def ec53842_1252_1_7606 :
    Nat :=
  ec53842_1252_1_303 ec53842_1252_1_7470

@[reducible] noncomputable def ec53842_1252_1_7610 :
    Nat :=
  ec53842_1252_1_96 ec53842_1252_1_7475

@[reducible] noncomputable def ec53842_1252_1_7611 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_7572

@[reducible] noncomputable def ec53842_1252_1_7612 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_7572

@[reducible] noncomputable def ec53842_1252_1_7620 :
    Nat :=
  ec53842_1252_1_104 ec53842_1252_1_7451

@[reducible] noncomputable def ec53842_1252_1_7628 :
    Nat :=
  Nat.add ec53842_1252_1_5137 ec53842_1252_1_4763

@[reducible] noncomputable def ec53842_1252_1_7630 :
    Nat :=
  ec53842_1252_1_5763 ec53842_1252_1_4000

@[reducible] noncomputable def ec53842_1252_1_7639 :
    Nat :=
  Nat.add ec53842_1252_1_4227 ec53842_1252_1_5526

@[reducible] noncomputable def ec53842_1252_1_7646 :
    Nat :=
  ec53842_1252_1_7612 (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_7654 :
    Nat :=
  ec53842_1252_1_6290 ec53842_1252_1_3214

@[reducible] noncomputable def ec53842_1252_1_7665 :
    Nat :=
  Nat.add ec53842_1252_1_4837 ec53842_1252_1_5149

@[reducible] noncomputable def ec53842_1252_1_7678 :
    Nat :=
  ec53842_1252_1_7611 (nat_lit 1)

@[reducible] noncomputable def ec53842_1252_1_7685 :
    Nat :=
  ec53842_1252_1_5173 ec53842_1252_1_4809

@[reducible] noncomputable def ec53842_1252_1_7697 :
    Nat :=
  ec53842_1252_1_301 ec53842_1252_1_7565

@[reducible] noncomputable def ec53842_1252_1_7701 :
    Nat :=
  ec53842_1252_1_18 ec53842_1252_1_7552

@[reducible] noncomputable def ec53842_1252_1_7714 :
    Nat :=
  ec53842_1252_1_287 ec53842_1252_1_7595

@[reducible] noncomputable def ec53842_1252_1_7715 :
    Nat :=
  ec53842_1252_1_162 ec53842_1252_1_7596

@[reducible] noncomputable def ec53842_1252_1_7723 :
    Nat :=
  Nat.mul (nat_lit 18446744073709551616) ec53842_1252_1_7646

@[reducible] noncomputable def ec53842_1252_1_7724 :
    Nat :=
  Nat.add ec53842_1252_1_4456 ec53842_1252_1_5539

@[reducible] noncomputable def ec53842_1252_1_7726 :
    Nat :=
  ec53842_1252_1_6648 ec53842_1252_1_2751

@[reducible] noncomputable def ec53842_1252_1_7748 :
    Nat :=
  Nat.add ec53842_1252_1_5019 ec53842_1252_1_5116

@[reducible] noncomputable def ec53842_1252_1_7751 :
    Nat :=
  ec53842_1252_1_6873 ec53842_1252_1_2435

@[reducible] noncomputable def ec53842_1252_1_7760 :
    Nat :=
  ec53842_1252_1_5198 ec53842_1252_1_5007

@[reducible] noncomputable def ec53842_1252_1_7768 :
    Nat :=
  ec53842_1252_1_5759 ec53842_1252_1_4266

@[reducible] noncomputable def ec53842_1252_1_7776 :
    Nat :=
  Nat.add ec53842_1252_1_4737 ec53842_1252_1_5293

@[reducible] noncomputable def ec53842_1252_1_7780 :
    Nat :=
  ec53842_1252_1_5889 ec53842_1252_1_4094

@[reducible] noncomputable def ec53842_1252_1_7789 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec53842_1252_1_7678

@[reducible] noncomputable def ec53842_1252_1_7794 :
    Nat :=
  ec53842_1252_1_282 ec53842_1252_1_7665

@[reducible] noncomputable def ec53842_1252_1_7798 :
    Nat :=
  ec53842_1252_1_248 ec53842_1252_1_7628

@[reducible] noncomputable def ec53842_1252_1_7806 :
    Nat :=
  Nat.add ec53842_1252_1_6364 ec53842_1252_1_3366

@[reducible] noncomputable def ec53842_1252_1_7808 :
    Nat :=
  ec53842_1252_1_1 ec53842_1252_1_7639

@[reducible] noncomputable def ec53842_1252_1_7842 :
    Nat :=
  Nat.add ec53842_1252_1_5727 ec53842_1252_1_4355

@[reducible] noncomputable def ec53842_1252_1_7843 :
    Nat :=
  ec53842_1252_1_5330 ec53842_1252_1_4947

@[reducible] noncomputable def ec53842_1252_1_7847 :
    Nat :=
  ec53842_1252_1_5889 ec53842_1252_1_4199

@[reducible] noncomputable def ec53842_1252_1_7852 :
    Nat :=
  ec53842_1252_1_6302 ec53842_1252_1_3649

@[reducible] noncomputable def ec53842_1252_1_7857 :
    Nat :=
  ec53842_1252_1_5884 ec53842_1252_1_4305

@[reducible] noncomputable def ec53842_1252_1_7863 :
    Nat :=
  ec53842_1252_1_6642 ec53842_1252_1_3071

@[reducible] noncomputable def ec53842_1252_1_7865 :
    Nat :=
  ec53842_1252_1_5753 ec53842_1252_1_4386

@[reducible] noncomputable def ec53842_1252_1_7876 :
    Nat :=
  ec53842_1252_1_287 ec53842_1252_1_7748

@[reducible] noncomputable def ec53842_1252_1_7883 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 5153960689663)) ec53842_1252_1_7724

@[reducible] noncomputable def ec53842_1252_1_7889 :
    Nat :=
  Nat.add ec53842_1252_1_5079 ec53842_1252_1_5276

@[reducible] noncomputable def ec53842_1252_1_7899 :
    Nat :=
  ec53842_1252_1_6302 ec53842_1252_1_3893

@[reducible] noncomputable def ec53842_1252_1_7901 :
    Nat :=
  ec53842_1252_1_5742 ec53842_1252_1_4538

@[reducible] noncomputable def ec53842_1252_1_7904 :
    Nat :=
  ec53842_1252_1_5743 ec53842_1252_1_4643

@[reducible] noncomputable def ec53842_1252_1_7907 :
    Nat :=
  ec53842_1252_1_6642 ec53842_1252_1_3299

@[reducible] noncomputable def ec53842_1252_1_7910 :
    Nat :=
  Nat.mul (nat_lit 10) ec53842_1252_1_7843

@[reducible] noncomputable def ec53842_1252_1_7914 :
    Nat :=
  ec53842_1252_1_5318 ec53842_1252_1_5069

@[reducible] noncomputable def ec53842_1252_1_7917 :
    Nat :=
  ec53842_1252_1_7612 ec53842_1252_1_638

@[reducible] noncomputable def ec53842_1252_1_7920 :
    Nat :=
  ec53842_1252_1_5887 ec53842_1252_1_4365

@[reducible] noncomputable def ec53842_1252_1_7923 :
    Nat :=
  ec53842_1252_1_5878 ec53842_1252_1_4427

@[reducible] noncomputable def ec53842_1252_1_7944 :
    Nat :=
  Nat.add ec53842_1252_1_5287 ec53842_1252_1_5087

@[reducible] noncomputable def ec53842_1252_1_7966 :
    Nat :=
  ec53842_1252_1_5753 ec53842_1252_1_4855

@[reducible] noncomputable def ec53842_1252_1_7970 :
    Nat :=
  Nat.mul (nat_lit 7) ec53842_1252_1_7914

@[reducible] noncomputable def ec53842_1252_1_7971 :
    Nat :=
  Nat.add ec53842_1252_1_5628 ec53842_1252_1_4827

@[reducible] noncomputable def ec53842_1252_1_7976 :
    Nat :=
  Nat.mul (nat_lit 256) ec53842_1252_1_7917

@[reducible] noncomputable def ec53842_1252_1_7979 :
    Nat :=
  Nat.add ec53842_1252_1_5139 ec53842_1252_1_5357

@[reducible] noncomputable def ec53842_1252_1_7993 :
    Nat :=
  ec53842_1252_1_5885 ec53842_1252_1_4669

@[reducible] noncomputable def ec53842_1252_1_8000 :
    Nat :=
  ec53842_1252_1_7110 ec53842_1252_1_2573

@[reducible] noncomputable def ec53842_1252_1_8002 :
    Nat :=
  ec53842_1252_1_7611 ec53842_1252_1_1045

@[reducible] noncomputable def ec53842_1252_1_8003 :
    Nat :=
  ec53842_1252_1_5887 ec53842_1252_1_4590

@[reducible] noncomputable def ec53842_1252_1_8009 :
    Nat :=
  ec53842_1252_1_6290 ec53842_1252_1_4030

@[reducible] noncomputable def ec53842_1252_1_8021 :
    Nat :=
  ec53842_1252_1_6642 ec53842_1252_1_3523

@[reducible] noncomputable def ec53842_1252_1_8024 :
    Nat :=
  ec53842_1252_1_248 ec53842_1252_1_7944

@[reducible] noncomputable def ec53842_1252_1_8029 :
    Nat :=
  ec53842_1252_1_308 ec53842_1252_1_7889

@[reducible] noncomputable def ec53842_1252_1_8042 :
    Nat :=
  ec53842_1252_1_6988 ec53842_1252_1_2991

@[reducible] noncomputable def ec53842_1252_1_8045 :
    Nat :=
  Nat.mul (nat_lit 10) ec53842_1252_1_8009

@[reducible] noncomputable def ec53842_1252_1_8051 :
    Nat :=
  ec53842_1252_1_5753 ec53842_1252_1_4998

@[reducible] noncomputable def ec53842_1252_1_8054 :
    Nat :=
  ec53842_1252_1_4868 ec53842_1252_1_5838

@[reducible] noncomputable def ec53842_1252_1_8055 :
    Nat :=
  ec53842_1252_1_5760 ec53842_1252_1_4944

@[reducible] noncomputable def ec53842_1252_1_8059 :
    Nat :=
  Nat.mul (nat_lit 10000) ec53842_1252_1_7966

@[reducible] noncomputable def ec53842_1252_1_8065 :
    Nat :=
  Nat.mul (nat_lit 2) ec53842_1252_1_8021

@[reducible] noncomputable def ec53842_1252_1_8066 :
    Nat :=
  ec53842_1252_1_7612 ec53842_1252_1_1722

@[reducible] noncomputable def ec53842_1252_1_8068 :
    Nat :=
  Nat.add ec53842_1252_1_5952 ec53842_1252_1_4642

@[reducible] noncomputable def ec53842_1252_1_8070 :
    Nat :=
  ec53842_1252_1_5878 ec53842_1252_1_4824

@[reducible] noncomputable def ec53842_1252_1_8075 :
    Nat :=
  ec53842_1252_1_5884 ec53842_1252_1_4824

@[reducible] noncomputable def ec53842_1252_1_8082 :
    Nat :=
  ec53842_1252_1_5887 ec53842_1252_1_4760

@[reducible] noncomputable def ec53842_1252_1_8084 :
    Nat :=
  ec53842_1252_1_6642 ec53842_1252_1_3705

@[reducible] noncomputable def ec53842_1252_1_8086 :
    Nat :=
  Nat.add ec53842_1252_1_6814 ec53842_1252_1_3189

@[reducible] noncomputable def ec53842_1252_1_8087 :
    Nat :=
  ec53842_1252_1_7110 ec53842_1252_1_2897

@[reducible] noncomputable def ec53842_1252_1_8092 :
    Nat :=
  ec53842_1252_1_6290 ec53842_1252_1_4181

@[reducible] noncomputable def ec53842_1252_1_8093 :
    Nat :=
  ec53842_1252_1_6302 ec53842_1252_1_4181

@[reducible] noncomputable def ec53842_1252_1_8095 :
    Nat :=
  ec53842_1252_1_5889 ec53842_1252_1_4735

@[reducible] noncomputable def ec53842_1252_1_8097 :
    Nat :=
  ec53842_1252_1_5738 ec53842_1252_1_5020

@[reducible] noncomputable def ec53842_1252_1_8113 :
    Nat :=
  Nat.add ec53842_1252_1_5157 ec53842_1252_1_5603

@[reducible] noncomputable def ec53842_1252_1_8117 :
    Nat :=
  ec53842_1252_1_287 ec53842_1252_1_7979

@[reducible] noncomputable def ec53842_1252_1_8122 :
    Nat :=
  ec53842_1252_1_6862 ec53842_1252_1_3532

@[reducible] noncomputable def ec53842_1252_1_8123 :
    Nat :=
  Nat.add ec53842_1252_1_4954 ec53842_1252_1_5819

@[reducible] noncomputable def ec53842_1252_1_8126 :
    Nat :=
  ec53842_1252_1_5759 ec53842_1252_1_5111

@[reducible] noncomputable def ec53842_1252_1_8127 :
    Nat :=
  Nat.add ec53842_1252_1_4887 ec53842_1252_1_5813

@[reducible] noncomputable def ec53842_1252_1_8128 :
    Nat :=
  ec53842_1252_1_5773 ec53842_1252_1_5077

@[reducible] noncomputable def ec53842_1252_1_8131 :
    Nat :=
  Nat.mul (nat_lit 10000) ec53842_1252_1_8097

@[reducible] noncomputable def ec53842_1252_1_8132 :
    Nat :=
  ec53842_1252_1_6642 ec53842_1252_1_3820

@[reducible] noncomputable def ec53842_1252_1_8133 :
    Nat :=
  ec53842_1252_1_5763 ec53842_1252_1_5055

@[reducible] noncomputable def ec53842_1252_1_8135 :
    Nat :=
  ec53842_1252_1_5738 ec53842_1252_1_5142

@[reducible] noncomputable def ec53842_1252_1_8138 :
    Nat :=
  ec53842_1252_1_5750 ec53842_1252_1_5055

@[reducible] noncomputable def ec53842_1252_1_8139 :
    Nat :=
  ec53842_1252_1_5878 ec53842_1252_1_4971

@[reducible] noncomputable def ec53842_1252_1_8140 :
    Nat :=
  ec53842_1252_1_5768 ec53842_1252_1_5089

@[reducible] noncomputable def ec53842_1252_1_8143 :
    Nat :=
  ec53842_1252_1_6302 ec53842_1252_1_4375

@[reducible] noncomputable def ec53842_1252_1_8144 :
    Nat :=
  ec53842_1252_1_5753 ec53842_1252_1_5111

@[reducible] noncomputable def ec53842_1252_1_8145 :
    Nat :=
  Nat.add ec53842_1252_1_4622 ec53842_1252_1_6081

@[reducible] noncomputable def ec53842_1252_1_8146 :
    Nat :=
  ec53842_1252_1_7611 ec53842_1252_1_1985

@[reducible] noncomputable def ec53842_1252_1_8150 :
    Nat :=
  ec53842_1252_1_5760 ec53842_1252_1_5077

@[reducible] noncomputable def ec53842_1252_1_8151 :
    Nat :=
  ec53842_1252_1_5882 ec53842_1252_1_4935

@[reducible] noncomputable def ec53842_1252_1_8152 :
    Nat :=
  ec53842_1252_1_5887 ec53842_1252_1_4935

@[reducible] noncomputable def ec53842_1252_1_8153 :
    Nat :=
  ec53842_1252_1_7612 ec53842_1252_1_1985

@[reducible] noncomputable def ec53842_1252_1_8158 :
    Nat :=
  ec53842_1252_1_5884 ec53842_1252_1_4971

@[reducible] noncomputable def ec53842_1252_1_8163 :
    Nat :=
  ec53842_1252_1_5737 ec53842_1252_1_5163

@[reducible] noncomputable def ec53842_1252_1_8164 :
    Nat :=
  ec53842_1252_1_7110 ec53842_1252_1_3052

@[reducible] noncomputable def ec53842_1252_1_8170 :
    Nat :=
  ec53842_1252_1_311 ec53842_1252_1_8068

@[reducible] noncomputable def ec53842_1252_1_8176 :
    Nat :=
  ec53842_1252_1_73 ec53842_1252_1_8054

@[reducible] noncomputable def ec53842_1252_1_8178 :
    Nat :=
  Nat.add ec53842_1252_1_4170 ec53842_1252_1_6524

@[reducible] noncomputable def ec53842_1252_1_8179 :
    Nat :=
  ec53842_1252_1_5750 ec53842_1252_1_5204

@[reducible] noncomputable def ec53842_1252_1_8181 :
    Nat :=
  ec53842_1252_1_7110 ec53842_1252_1_3209

@[reducible] noncomputable def ec53842_1252_1_8182 :
    Nat :=
  ec53842_1252_1_5878 ec53842_1252_1_5088

@[reducible] noncomputable def ec53842_1252_1_8184 :
    Nat :=
  Nat.mul (nat_lit 4096) ec53842_1252_1_8144

@[reducible] noncomputable def ec53842_1252_1_8185 :
    Nat :=
  ec53842_1252_1_6642 ec53842_1252_1_4034

@[reducible] noncomputable def ec53842_1252_1_8187 :
    Nat :=
  ec53842_1252_1_5743 ec53842_1252_1_5309

@[reducible] noncomputable def ec53842_1252_1_8188 :
    Nat :=
  ec53842_1252_1_5737 ec53842_1252_1_5309

@[reducible] noncomputable def ec53842_1252_1_8189 :
    Nat :=
  Nat.mul (nat_lit 2) ec53842_1252_1_8122

@[reducible] noncomputable def ec53842_1252_1_8193 :
    Nat :=
  Nat.add ec53842_1252_1_5379 ec53842_1252_1_5552

@[reducible] noncomputable def ec53842_1252_1_8194 :
    Nat :=
  ec53842_1252_1_5774 ec53842_1252_1_5226

@[reducible] noncomputable def ec53842_1252_1_8197 :
    Nat :=
  ec53842_1252_1_7611 ec53842_1252_1_2336

@[reducible] noncomputable def ec53842_1252_1_8198 :
    Nat :=
  ec53842_1252_1_5885 ec53842_1252_1_5130

@[reducible] noncomputable def ec53842_1252_1_8199 :
    Nat :=
  ec53842_1252_1_6997 ec53842_1252_1_3535

@[reducible] noncomputable def ec53842_1252_1_8202 :
    Nat :=
  ec53842_1252_1_5884 ec53842_1252_1_5088

@[reducible] noncomputable def ec53842_1252_1_8207 :
    Nat :=
  ec53842_1252_1_5887 ec53842_1252_1_5115

@[reducible] noncomputable def ec53842_1252_1_8208 :
    Nat :=
  Nat.mul (nat_lit 90) ec53842_1252_1_8133

@[reducible] noncomputable def ec53842_1252_1_8209 :
    Nat :=
  ec53842_1252_1_5889 ec53842_1252_1_5130

@[reducible] noncomputable def ec53842_1252_1_8213 :
    Nat :=
  Nat.mul (nat_lit 4) ec53842_1252_1_8139

@[reducible] noncomputable def ec53842_1252_1_8216 :
    Nat :=
  ec53842_1252_1_6290 ec53842_1252_1_4639

@[reducible] noncomputable def ec53842_1252_1_8218 :
    Nat :=
  ec53842_1252_1_5738 ec53842_1252_1_5206

@[reducible] noncomputable def ec53842_1252_1_8220 :
    Nat :=
  ec53842_1252_1_5742 ec53842_1252_1_5206

@[reducible] noncomputable def ec53842_1252_1_8221 :
    Nat :=
  ec53842_1252_1_5773 ec53842_1252_1_5286

@[reducible] noncomputable def ec53842_1252_1_8222 :
    Nat :=
  Nat.mul (nat_lit 90) ec53842_1252_1_8140

@[reducible] noncomputable def ec53842_1252_1_8223 :
    Nat :=
  Nat.mul (nat_lit 1024) ec53842_1252_1_8126

@[reducible] noncomputable def ec53842_1252_1_8227 :
    Nat :=
  Nat.mul (nat_lit 20000) ec53842_1252_1_8138

@[reducible] noncomputable def ec53842_1252_1_8229 :
    Nat :=
  ec53842_1252_1_6648 ec53842_1252_1_4034

@[reducible] noncomputable def ec53842_1252_1_8234 :
    Nat :=
  ec53842_1252_1_248 ec53842_1252_1_8123

@[reducible] noncomputable def ec53842_1252_1_8236 :
    Nat :=
  ec53842_1252_1_311 ec53842_1252_1_8127

@[reducible] noncomputable def ec53842_1252_1_8240 :
    Nat :=
  ec53842_1252_1_26 ec53842_1252_1_8145

@[reducible] noncomputable def ec53842_1252_1_8246 :
    Nat :=
  ec53842_1252_1_6648 ec53842_1252_1_4218

@[reducible] noncomputable def ec53842_1252_1_8257 :
    Nat :=
  ec53842_1252_1_5884 ec53842_1252_1_5205

@[reducible] noncomputable def ec53842_1252_1_8261 :
    Nat :=
  ec53842_1252_1_7123 ec53842_1252_1_3441

@[reducible] noncomputable def ec53842_1252_1_8263 :
    Nat :=
  ec53842_1252_1_5882 ec53842_1252_1_5258

@[reducible] noncomputable def ec53842_1252_1_8267 :
    Nat :=
  ec53842_1252_1_6302 ec53842_1252_1_4835

@[reducible] noncomputable def ec53842_1252_1_8272 :
    Nat :=
  Nat.mul (nat_lit 10) ec53842_1252_1_8199

@[reducible] noncomputable def ec53842_1252_1_8280 :
    Nat :=
  Nat.mul (nat_lit 8) ec53842_1252_1_8218

@[reducible] noncomputable def ec53842_1252_1_8282 :
    Nat :=
  ec53842_1252_1_5738 ec53842_1252_1_5430

@[reducible] noncomputable def ec53842_1252_1_8283 :
    Nat :=
  ec53842_1252_1_5878 ec53842_1252_1_5205

@[reducible] noncomputable def ec53842_1252_1_8289 :
    Nat :=
  ec53842_1252_1_5753 ec53842_1252_1_5374

@[reducible] noncomputable def ec53842_1252_1_8295 :
    Nat :=
  ec53842_1252_1_7611 ec53842_1252_1_2413

@[reducible] noncomputable def ec53842_1252_1_8300 :
    Nat :=
  Nat.mul (nat_lit 4) ec53842_1252_1_8188

@[reducible] noncomputable def ec53842_1252_1_8304 :
    Nat :=
  ec53842_1252_1_287 ec53842_1252_1_8193

@[reducible] noncomputable def ec53842_1252_1_8318 :
    Nat :=
  Nat.add ec53842_1252_1_4844 ec53842_1252_1_6333

@[reducible] noncomputable def ec53842_1252_1_8324 :
    Nat :=
  Nat.mul (nat_lit 4096) ec53842_1252_1_8283

@[reducible] noncomputable def ec53842_1252_1_8326 :
    Nat :=
  Nat.add ec53842_1252_1_3627 ec53842_1252_1_7065

@[reducible] noncomputable def ec53842_1252_1_8328 :
    Nat :=
  ec53842_1252_1_7611 ec53842_1252_1_2581

@[reducible] noncomputable def ec53842_1252_1_8333 :
    Nat :=
  Nat.add ec53842_1252_1_6082 ec53842_1252_1_5059

@[reducible] noncomputable def ec53842_1252_1_8334 :
    Nat :=
  ec53842_1252_1_5882 ec53842_1252_1_5376

@[reducible] noncomputable def ec53842_1252_1_8336 :
    Nat :=
  ec53842_1252_1_6409 ec53842_1252_1_4781

@[reducible] noncomputable def ec53842_1252_1_8337 :
    Nat :=
  ec53842_1252_1_5753 ec53842_1252_1_5491

@[reducible] noncomputable def ec53842_1252_1_8338 :
    Nat :=
  ec53842_1252_1_5742 ec53842_1252_1_5486

@[reducible] noncomputable def ec53842_1252_1_8349 :
    Nat :=
  Nat.add ec53842_1252_1_7332 ec53842_1252_1_3139

@[reducible] noncomputable def ec53842_1252_1_8350 :
    Nat :=
  Nat.add ec53842_1252_1_5876 ec53842_1252_1_5400

@[reducible] noncomputable def ec53842_1252_1_8369 :
    Nat :=
  ec53842_1252_1_5759 ec53842_1252_1_5491

@[reducible] noncomputable def ec53842_1252_1_8370 :
    Nat :=
  ec53842_1252_1_5885 ec53842_1252_1_5336

@[reducible] noncomputable def ec53842_1252_1_8371 :
    Nat :=
  Nat.mul (nat_lit 10) ec53842_1252_1_8246

@[reducible] noncomputable def ec53842_1252_1_8377 :
    Nat :=
  Nat.add ec53842_1252_1_5298 ec53842_1252_1_6014

@[reducible] noncomputable def ec53842_1252_1_8379 :
    Nat :=
  ec53842_1252_1_6648 ec53842_1252_1_4378

@[reducible] noncomputable def ec53842_1252_1_8401 :
    Nat :=
  Nat.add ec53842_1252_1_5215 ec53842_1252_1_6108

@[reducible] noncomputable def ec53842_1252_1_8409 :
    Nat :=
  ec53842_1252_1_7123 ec53842_1252_1_3947

@[reducible] noncomputable def ec53842_1252_1_8426 :
    Nat :=
  ec53842_1252_1_6290 ec53842_1252_1_5147

@[reducible] noncomputable def ec53842_1252_1_8433 :
    Nat :=
  ec53842_1252_1_6988 ec53842_1252_1_4006

@[reducible] noncomputable def ec53842_1252_1_8440 :
    Nat :=
  ec53842_1252_1_5885 ec53842_1252_1_5477

@[reducible] noncomputable def ec53842_1252_1_8441 :
    Nat :=
  Nat.add ec53842_1252_1_5629 ec53842_1252_1_5718

@[reducible] noncomputable def ec53842_1252_1_8445 :
    Nat :=
  ec53842_1252_1_81 ec53842_1252_1_8350

@[reducible] noncomputable def ec53842_1252_1_8447 :
    Nat :=
  ec53842_1252_1_308 ec53842_1252_1_8333

@[reducible] noncomputable def ec53842_1252_1_8452 :
    Nat :=
  ec53842_1252_1_104 ec53842_1252_1_8326

@[reducible] noncomputable def ec53842_1252_1_8456 :
    Nat :=
  ec53842_1252_1_308 ec53842_1252_1_8377

@[reducible] noncomputable def ec53842_1252_1_8457 :
    Nat :=
  ec53842_1252_1_21 ec53842_1252_1_8318

@[reducible] noncomputable def ec53842_1252_1_8473 :
    Nat :=
  ec53842_1252_1_6302 ec53842_1252_1_5274

@[reducible] noncomputable def ec53842_1252_1_8478 :
    Nat :=
  Nat.add ec53842_1252_1_6245 ec53842_1252_1_5261

@[reducible] noncomputable def ec53842_1252_1_8493 :
    Nat :=
  Nat.add ec53842_1252_1_5444 ec53842_1252_1_6106

@[reducible] noncomputable def ec53842_1252_1_8519 :
    Nat :=
  ec53842_1252_1_282 ec53842_1252_1_8401

@[reducible] noncomputable def ec53842_1252_1_8522 :
    Nat :=
  Nat.add ec53842_1252_1_4940 ec53842_1252_1_6602

@[reducible] noncomputable def ec53842_1252_1_8527 :
    Nat :=
  Nat.add ec53842_1252_1_4037 ec53842_1252_1_7143

@[reducible] noncomputable def ec53842_1252_1_8532 :
    Nat :=
  Nat.add ec53842_1252_1_4010 ec53842_1252_1_7171

@[reducible] noncomputable def ec53842_1252_1_8543 :
    Nat :=
  ec53842_1252_1_6988 ec53842_1252_1_4395

@[reducible] noncomputable def ec53842_1252_1_8553 :
    Nat :=
  Nat.add ec53842_1252_1_6619 ec53842_1252_1_4972

@[reducible] noncomputable def ec53842_1252_1_8569 :
    Nat :=
  ec53842_1252_1_34 ec53842_1252_1_8478

@[reducible] noncomputable def ec53842_1252_1_8580 :
    Nat :=
  ec53842_1252_1_6862 ec53842_1252_1_4746

@[reducible] noncomputable def ec53842_1252_1_8588 :
    Nat :=
  Nat.add ec53842_1252_1_6374 ec53842_1252_1_5347

@[reducible] noncomputable def ec53842_1252_1_8594 :
    Nat :=
  ec53842_1252_1_6988 ec53842_1252_1_4614

@[reducible] noncomputable def ec53842_1252_1_8610 :
    Nat :=
  ec53842_1252_1_18 ec53842_1252_1_8522

@[reducible] noncomputable def ec53842_1252_1_8612 :
    Nat :=
  ec53842_1252_1_104 ec53842_1252_1_8527

@[reducible] noncomputable def ec53842_1252_1_8613 :
    Nat :=
  ec53842_1252_1_104 ec53842_1252_1_8532

@[reducible] noncomputable def ec53842_1252_1_8614 :
    Nat :=
  Nat.add ec53842_1252_1_5094 ec53842_1252_1_6664

@[reducible] noncomputable def ec53842_1252_1_8632 :
    Nat :=
  Nat.add ec53842_1252_1_4503 ec53842_1252_1_7119

@[reducible] noncomputable def ec53842_1252_1_8645 :
    Nat :=
  Nat.add ec53842_1252_1_6498 ec53842_1252_1_5347

@[reducible] noncomputable def ec53842_1252_1_8651 :
    Nat :=
  ec53842_1252_1_7611 ec53842_1252_1_3748

@[reducible] noncomputable def ec53842_1252_1_8657 :
    Nat :=
  Nat.add ec53842_1252_1_5644 ec53842_1252_1_6264

@[reducible] noncomputable def ec53842_1252_1_8681 :
    Nat :=
  ec53842_1252_1_6873 ec53842_1252_1_5113

@[reducible] noncomputable def ec53842_1252_1_8682 :
    Nat :=
  Nat.add ec53842_1252_1_4920 ec53842_1252_1_6935

@[reducible] noncomputable def ec53842_1252_1_8689 :
    Nat :=
  Nat.add ec53842_1252_1_6565 ec53842_1252_1_5445

@[reducible] noncomputable def ec53842_1252_1_8690 :
    Nat :=
  Nat.add ec53842_1252_1_5315 ec53842_1252_1_6664

@[reducible] noncomputable def ec53842_1252_1_8710 :
    Nat :=
  ec53842_1252_1_6648 ec53842_1252_1_5342

@[reducible] noncomputable def ec53842_1252_1_8714 :
    Nat :=
  Nat.add ec53842_1252_1_4352 ec53842_1252_1_7269

@[reducible] noncomputable def ec53842_1252_1_8720 :
    Nat :=
  ec53842_1252_1_188 ec53842_1252_1_8614

@[reducible] noncomputable def ec53842_1252_1_8729 :
    Nat :=
  ec53842_1252_1_248 ec53842_1252_1_8657

@[reducible] noncomputable def ec53842_1252_1_8746 :
    Nat :=
  Nat.add ec53842_1252_1_5289 ec53842_1252_1_6837

@[reducible] noncomputable def ec53842_1252_1_8761 :
    Nat :=
  Nat.add ec53842_1252_1_6662 ec53842_1252_1_5347

@[reducible] noncomputable def ec53842_1252_1_8771 :
    Nat :=
  ec53842_1252_1_6642 ec53842_1252_1_5521

@[reducible] noncomputable def ec53842_1252_1_8783 :
    Nat :=
  ec53842_1252_1_6862 ec53842_1252_1_5229

@[reducible] noncomputable def ec53842_1252_1_8796 :
    Nat :=
  ec53842_1252_1_188 ec53842_1252_1_8690

@[reducible] noncomputable def ec53842_1252_1_8798 :
    Nat :=
  ec53842_1252_1_1 ec53842_1252_1_8682

@[reducible] noncomputable def ec53842_1252_1_8801 :
    Nat :=
  ec53842_1252_1_104 ec53842_1252_1_8714

@[reducible] noncomputable def ec53842_1252_1_8805 :
    Nat :=
  Nat.add ec53842_1252_1_6369 ec53842_1252_1_5928

@[reducible] noncomputable def ec53842_1252_1_8808 :
    Nat :=
  Nat.add ec53842_1252_1_5248 ec53842_1252_1_6914

@[reducible] noncomputable def ec53842_1252_1_8812 :
    Nat :=
  Nat.add ec53842_1252_1_6397 ec53842_1252_1_6012

@[reducible] noncomputable def ec53842_1252_1_8814 :
    Nat :=
  Nat.mul (nat_lit 256) ec53842_1252_1_8783

@[reducible] noncomputable def ec53842_1252_1_8815 :
    Nat :=
  Nat.add ec53842_1252_1_5252 ec53842_1252_1_6923

@[reducible] noncomputable def ec53842_1252_1_8818 :
    Nat :=
  ec53842_1252_1_6873 ec53842_1252_1_5425

@[reducible] noncomputable def ec53842_1252_1_8831 :
    Nat :=
  Nat.add ec53842_1252_1_6657 ec53842_1252_1_5480

@[reducible] noncomputable def ec53842_1252_1_8834 :
    Nat :=
  Nat.add ec53842_1252_1_6359 ec53842_1252_1_5970

@[reducible] noncomputable def ec53842_1252_1_8835 :
    Nat :=
  Nat.add ec53842_1252_1_6342 ec53842_1252_1_5934

@[reducible] noncomputable def ec53842_1252_1_8857 :
    Nat :=
  ec53842_1252_1_109 ec53842_1252_1_8746

@[reducible] noncomputable def ec53842_1252_1_8862 :
    Nat :=
  Nat.add ec53842_1252_1_5392 ec53842_1252_1_6971

@[reducible] noncomputable def ec53842_1252_1_8870 :
    Nat :=
  Nat.add ec53842_1252_1_6467 ec53842_1252_1_5928

@[reducible] noncomputable def ec53842_1252_1_8875 :
    Nat :=
  Nat.add ec53842_1252_1_6308 ec53842_1252_1_6115

@[reducible] noncomputable def ec53842_1252_1_8878 :
    Nat :=
  Nat.add ec53842_1252_1_5380 ec53842_1252_1_6900

@[reducible] noncomputable def ec53842_1252_1_8881 :
    Nat :=
  Nat.add ec53842_1252_1_6344 ec53842_1252_1_6045

@[reducible] noncomputable def ec53842_1252_1_8882 :
    Nat :=
  Nat.add ec53842_1252_1_6957 ec53842_1252_1_5416

@[reducible] noncomputable def ec53842_1252_1_8888 :
    Nat :=
  ec53842_1252_1_6648 ec53842_1252_1_5856

@[reducible] noncomputable def ec53842_1252_1_8895 :
    Nat :=
  ec53842_1252_1_61 ec53842_1252_1_8808

@[reducible] noncomputable def ec53842_1252_1_8896 :
    Nat :=
  ec53842_1252_1_15 ec53842_1252_1_8815

@[reducible] noncomputable def ec53842_1252_1_8907 :
    Nat :=
  Nat.add ec53842_1252_1_6690 ec53842_1252_1_5795

@[reducible] noncomputable def ec53842_1252_1_8919 :
    Nat :=
  Nat.add ec53842_1252_1_6475 ec53842_1252_1_6069

@[reducible] noncomputable def ec53842_1252_1_8923 :
    Nat :=
  ec53842_1252_1_6642 ec53842_1252_1_5920

@[reducible] noncomputable def ec53842_1252_1_8924 :
    Nat :=
  Nat.add ec53842_1252_1_6126 ec53842_1252_1_6451

@[reducible] noncomputable def ec53842_1252_1_8926 :
    Nat :=
  Nat.add ec53842_1252_1_6612 ec53842_1252_1_5987

@[reducible] noncomputable def ec53842_1252_1_8934 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec53842_1252_1_8888

@[reducible] noncomputable def ec53842_1252_1_8936 :
    Nat :=
  Nat.add ec53842_1252_1_6046 ec53842_1252_1_6484

@[reducible] noncomputable def ec53842_1252_1_8946 :
    Nat :=
  ec53842_1252_1_320 ec53842_1252_1_8862

@[reducible] noncomputable def ec53842_1252_1_8948 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 196618)) ec53842_1252_1_8881

@[reducible] noncomputable def ec53842_1252_1_8955 :
    Nat :=
  Nat.add ec53842_1252_1_5804 ec53842_1252_1_6842

@[reducible] noncomputable def ec53842_1252_1_8965 :
    Nat :=
  ec53842_1252_1_6997 ec53842_1252_1_5711

@[reducible] noncomputable def ec53842_1252_1_8969 :
    Nat :=
  Nat.add ec53842_1252_1_6543 ec53842_1252_1_6099

@[reducible] noncomputable def ec53842_1252_1_8972 :
    Nat :=
  ec53842_1252_1_6642 ec53842_1252_1_6060

@[reducible] noncomputable def ec53842_1252_1_8979 :
    Nat :=
  Nat.add ec53842_1252_1_6546 ec53842_1252_1_6075

@[reducible] noncomputable def ec53842_1252_1_8980 :
    Nat :=
  ec53842_1252_1_7123 ec53842_1252_1_5489

@[reducible] noncomputable def ec53842_1252_1_8993 :
    Nat :=
  Nat.add ec53842_1252_1_6855 ec53842_1252_1_5987

@[reducible] noncomputable def ec53842_1252_1_8995 :
    Nat :=
  Nat.mul (nat_lit 10000) ec53842_1252_1_8965

@[reducible] noncomputable def ec53842_1252_1_9005 :
    Nat :=
  Nat.add ec53842_1252_1_6755 ec53842_1252_1_6089

@[reducible] noncomputable def ec53842_1252_1_9006 :
    Nat :=
  Nat.add ec53842_1252_1_6677 ec53842_1252_1_6115

@[reducible] noncomputable def ec53842_1252_1_9010 :
    Nat :=
  Nat.add ec53842_1252_1_6317 ec53842_1252_1_6510

@[reducible] noncomputable def ec53842_1252_1_9020 :
    Nat :=
  Nat.add ec53842_1252_1_7599 ec53842_1252_1_4892

@[reducible] noncomputable def ec53842_1252_1_9025 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 744488)) ec53842_1252_1_8979

@[reducible] noncomputable def ec53842_1252_1_9029 :
    Nat :=
  ec53842_1252_1_227 ec53842_1252_1_8969

@[reducible] noncomputable def ec53842_1252_1_9039 :
    Nat :=
  ec53842_1252_1_6873 ec53842_1252_1_6101

@[reducible] noncomputable def ec53842_1252_1_9040 :
    Nat :=
  Nat.add ec53842_1252_1_6831 ec53842_1252_1_6138

@[reducible] noncomputable def ec53842_1252_1_9042 :
    Nat :=
  ec53842_1252_1_6642 ec53842_1252_1_6337

@[reducible] noncomputable def ec53842_1252_1_9046 :
    Nat :=
  Nat.add ec53842_1252_1_6550 ec53842_1252_1_6351

@[reducible] noncomputable def ec53842_1252_1_9074 :
    Nat :=
  ec53842_1252_1_271 ec53842_1252_1_9020

@[reducible] noncomputable def ec53842_1252_1_9075 :
    Nat :=
  Nat.add ec53842_1252_1_6954 ec53842_1252_1_6066

@[reducible] noncomputable def ec53842_1252_1_9090 :
    Nat :=
  Nat.add ec53842_1252_1_6520 ec53842_1252_1_6563

@[reducible] noncomputable def ec53842_1252_1_9109 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 4894)) ec53842_1252_1_9046

@[reducible] noncomputable def ec53842_1252_1_9117 :
    Nat :=
  Nat.add ec53842_1252_1_6760 ec53842_1252_1_6425

@[reducible] noncomputable def ec53842_1252_1_9121 :
    Nat :=
  Nat.add ec53842_1252_1_6765 ec53842_1252_1_6406

@[reducible] noncomputable def ec53842_1252_1_9133 :
    Nat :=
  ec53842_1252_1_6529 ec53842_1252_1_6680

@[reducible] noncomputable def ec53842_1252_1_9166 :
    Nat :=
  ec53842_1252_1_6646 ec53842_1252_1_6753

@[reducible] noncomputable def ec53842_1252_1_9179 :
    Nat :=
  Nat.add ec53842_1252_1_6636 ec53842_1252_1_6762

@[reducible] noncomputable def ec53842_1252_1_9182 :
    Nat :=
  Nat.add ec53842_1252_1_5751 ec53842_1252_1_7527

@[reducible] noncomputable def ec53842_1252_1_9191 :
    Nat :=
  Nat.add ec53842_1252_1_6993 ec53842_1252_1_6421

@[reducible] noncomputable def ec53842_1252_1_9195 :
    Nat :=
  Nat.add ec53842_1252_1_7760 ec53842_1252_1_5416

@[reducible] noncomputable def ec53842_1252_1_9237 :
    Nat :=
  Nat.add ec53842_1252_1_7401 ec53842_1252_1_6054

@[reducible] noncomputable def ec53842_1252_1_9244 :
    Nat :=
  Nat.add ec53842_1252_1_6385 ec53842_1252_1_7209

@[reducible] noncomputable def ec53842_1252_1_9275 :
    Nat :=
  Nat.add ec53842_1252_1_6725 ec53842_1252_1_6961

@[reducible] noncomputable def ec53842_1252_1_9278 :
    Nat :=
  Nat.add ec53842_1252_1_6711 ec53842_1252_1_6884

@[reducible] noncomputable def ec53842_1252_1_9288 :
    Nat :=
  Nat.add ec53842_1252_1_6440 ec53842_1252_1_7181

@[reducible] noncomputable def ec53842_1252_1_9311 :
    Nat :=
  ec53842_1252_1_148 ec53842_1252_1_9244

@[reducible] noncomputable def ec53842_1252_1_9326 :
    Nat :=
  Nat.add ec53842_1252_1_7051 ec53842_1252_1_6670

@[reducible] noncomputable def ec53842_1252_1_9335 :
    Nat :=
  ec53842_1252_1_254 ec53842_1252_1_9288

@[reducible] noncomputable def ec53842_1252_1_9358 :
    Nat :=
  Nat.add ec53842_1252_1_7715 ec53842_1252_1_6032

@[reducible] noncomputable def ec53842_1252_1_9367 :
    Nat :=
  ec53842_1252_1_24 ec53842_1252_1_9326

@[reducible] noncomputable def ec53842_1252_1_9424 :
    Nat :=
  Nat.add ec53842_1252_1_6608 ec53842_1252_1_7550

@[reducible] noncomputable def ec53842_1252_1_9524 :
    Nat :=
  Nat.add ec53842_1252_1_7620 ec53842_1252_1_6877

@[reducible] noncomputable def ec53842_1252_1_9531 :
    Nat :=
  Nat.add ec53842_1252_1_5686 ec53842_1252_1_8336

@[reducible] noncomputable def ec53842_1252_1_9563 :
    Nat :=
  Nat.add ec53842_1252_1_6992 ec53842_1252_1_7603

@[reducible] noncomputable def ec53842_1252_1_9970 :
    Nat :=
  Nat.add ec53842_1252_1_6808 ec53842_1252_1_8645

@[reducible] noncomputable def ec53842_1252_1_9971 :
    Nat :=
  Nat.add ec53842_1252_1_7726 ec53842_1252_1_8065

@[reducible] noncomputable def ec53842_1252_1_9974 :
    Nat :=
  Nat.add ec53842_1252_1_6752 ec53842_1252_1_8689

@[reducible] noncomputable def ec53842_1252_1_9975 :
    Nat :=
  Nat.add ec53842_1252_1_7601 ec53842_1252_1_8202

@[reducible] noncomputable def ec53842_1252_1_9988 :
    Nat :=
  Nat.add ec53842_1252_1_7910 ec53842_1252_1_7970

@[reducible] noncomputable def ec53842_1252_1_9989 :
    Nat :=
  Nat.add ec53842_1252_1_7322 ec53842_1252_1_8473

@[reducible] noncomputable def ec53842_1252_1_9991 :
    Nat :=
  Nat.add ec53842_1252_1_7377 ec53842_1252_1_8433

@[reducible] noncomputable def ec53842_1252_1_9992 :
    Nat :=
  Nat.add ec53842_1252_1_6621 ec53842_1252_1_8812

@[reducible] noncomputable def ec53842_1252_1_9994 :
    Nat :=
  Nat.add ec53842_1252_1_6609 ec53842_1252_1_8805

@[reducible] noncomputable def ec53842_1252_1_9995 :
    Nat :=
  Nat.add ec53842_1252_1_8070 ec53842_1252_1_7857

@[reducible] noncomputable def ec53842_1252_1_9996 :
    Nat :=
  Nat.add ec53842_1252_1_8092 ec53842_1252_1_7852

@[reducible] noncomputable def ec53842_1252_1_9997 :
    Nat :=
  Nat.add ec53842_1252_1_7630 ec53842_1252_1_8227

@[reducible] noncomputable def ec53842_1252_1_10000 :
    Nat :=
  Nat.add ec53842_1252_1_8452 ec53842_1252_1_7333

@[reducible] noncomputable def ec53842_1252_1_10001 :
    Nat :=
  Nat.add ec53842_1252_1_7610 ec53842_1252_1_8240

@[reducible] noncomputable def ec53842_1252_1_10002 :
    Nat :=
  Nat.add ec53842_1252_1_7193 ec53842_1252_1_8553

@[reducible] noncomputable def ec53842_1252_1_10003 :
    Nat :=
  ec53842_1252_1_251 ec53842_1252_1_9974

@[reducible] noncomputable def ec53842_1252_1_10004 :
    Nat :=
  ec53842_1252_1_151 ec53842_1252_1_9971

@[reducible] noncomputable def ec53842_1252_1_10005 :
    Nat :=
  ec53842_1252_1_127 ec53842_1252_1_9975

@[reducible] noncomputable def ec53842_1252_1_10006 :
    Nat :=
  ec53842_1252_1_254 ec53842_1252_1_9970

@[reducible] noncomputable def ec53842_1252_1_10007 :
    Nat :=
  Nat.add ec53842_1252_1_6708 ec53842_1252_1_8834

@[reducible] noncomputable def ec53842_1252_1_10008 :
    Nat :=
  Nat.add ec53842_1252_1_7798 ec53842_1252_1_8176

@[reducible] noncomputable def ec53842_1252_1_10009 :
    Nat :=
  Nat.add ec53842_1252_1_6423 ec53842_1252_1_8948

@[reducible] noncomputable def ec53842_1252_1_10010 :
    Nat :=
  ec53842_1252_1_7335 ec53842_1252_1_8543

@[reducible] noncomputable def ec53842_1252_1_10011 :
    Nat :=
  Nat.add ec53842_1252_1_8594 ec53842_1252_1_7170

@[reducible] noncomputable def ec53842_1252_1_10012 :
    Nat :=
  Nat.add ec53842_1252_1_7360 ec53842_1252_1_8473

@[reducible] noncomputable def ec53842_1252_1_10013 :
    Nat :=
  Nat.add ec53842_1252_1_8045 ec53842_1252_1_7899

@[reducible] noncomputable def ec53842_1252_1_10014 :
    Nat :=
  Nat.add ec53842_1252_1_8184 ec53842_1252_1_7768

@[reducible] noncomputable def ec53842_1252_1_10015 :
    Nat :=
  Nat.add ec53842_1252_1_6262 ec53842_1252_1_9010

@[reducible] noncomputable def ec53842_1252_1_10016 :
    Nat :=
  Nat.add ec53842_1252_1_7219 ec53842_1252_1_8588

@[reducible] noncomputable def ec53842_1252_1_10017 :
    Nat :=
  Nat.add ec53842_1252_1_7808 ec53842_1252_1_8178

@[reducible] noncomputable def ec53842_1252_1_10018 :
    Nat :=
  Nat.add ec53842_1252_1_6671 ec53842_1252_1_8835

@[reducible] noncomputable def ec53842_1252_1_10019 :
    Nat :=
  Nat.add ec53842_1252_1_7907 ec53842_1252_1_8084

@[reducible] noncomputable def ec53842_1252_1_10020 :
    Nat :=
  Nat.add ec53842_1252_1_7654 ec53842_1252_1_8267

@[reducible] noncomputable def ec53842_1252_1_10021 :
    Nat :=
  Nat.add ec53842_1252_1_8189 ec53842_1252_1_7751

@[reducible] noncomputable def ec53842_1252_1_10022 :
    Nat :=
  ec53842_1252_1_247 ec53842_1252_1_9992

@[reducible] noncomputable def ec53842_1252_1_10023 :
    Nat :=
  Nat.add ec53842_1252_1_8801 ec53842_1252_1_6824

@[reducible] noncomputable def ec53842_1252_1_10024 :
    Nat :=
  ec53842_1252_1_142 ec53842_1252_1_10002

@[reducible] noncomputable def ec53842_1252_1_10025 :
    Nat :=
  ec53842_1252_1_43 ec53842_1252_1_9996

@[reducible] noncomputable def ec53842_1252_1_10026 :
    Nat :=
  ec53842_1252_1_104 ec53842_1252_1_9995

@[reducible] noncomputable def ec53842_1252_1_10027 :
    Nat :=
  ec53842_1252_1_81 ec53842_1252_1_9997

@[reducible] noncomputable def ec53842_1252_1_10028 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 255999)) ec53842_1252_1_9988

@[reducible] noncomputable def ec53842_1252_1_10029 :
    Nat :=
  ec53842_1252_1_60 ec53842_1252_1_9989

@[reducible] noncomputable def ec53842_1252_1_10030 :
    Nat :=
  ec53842_1252_1_185 ec53842_1252_1_9991

@[reducible] noncomputable def ec53842_1252_1_10031 :
    Nat :=
  ec53842_1252_1_174 ec53842_1252_1_9994

@[reducible] noncomputable def ec53842_1252_1_10032 :
    Nat :=
  Nat.add ec53842_1252_1_7842 ec53842_1252_1_8170

@[reducible] noncomputable def ec53842_1252_1_10034 :
    Nat :=
  Nat.add ec53842_1252_1_7865 ec53842_1252_1_8223

@[reducible] noncomputable def ec53842_1252_1_10035 :
    Nat :=
  Nat.add ec53842_1252_1_9367 ec53842_1252_1_5044

@[reducible] noncomputable def ec53842_1252_1_10036 :
    Nat :=
  Nat.add ec53842_1252_1_8612 ec53842_1252_1_7228

@[reducible] noncomputable def ec53842_1252_1_10037 :
    Nat :=
  Nat.add ec53842_1252_1_6713 ec53842_1252_1_8870

@[reducible] noncomputable def ec53842_1252_1_10038 :
    Nat :=
  Nat.add ec53842_1252_1_8771 ec53842_1252_1_6903

@[reducible] noncomputable def ec53842_1252_1_10039 :
    Nat :=
  Nat.add ec53842_1252_1_7923 ec53842_1252_1_8158

@[reducible] noncomputable def ec53842_1252_1_10040 :
    Nat :=
  Nat.add ec53842_1252_1_6994 ec53842_1252_1_8720

@[reducible] noncomputable def ec53842_1252_1_10041 :
    Nat :=
  Nat.add ec53842_1252_1_8710 ec53842_1252_1_7099

@[reducible] noncomputable def ec53842_1252_1_10042 :
    Nat :=
  Nat.add ec53842_1252_1_7847 ec53842_1252_1_8209

@[reducible] noncomputable def ec53842_1252_1_10043 :
    Nat :=
  Nat.add ec53842_1252_1_7971 ec53842_1252_1_8086

@[reducible] noncomputable def ec53842_1252_1_10044 :
    Nat :=
  Nat.add ec53842_1252_1_8095 ec53842_1252_1_7993

@[reducible] noncomputable def ec53842_1252_1_10045 :
    Nat :=
  Nat.add ec53842_1252_1_8295 ec53842_1252_1_7789

@[reducible] noncomputable def ec53842_1252_1_10046 :
    Nat :=
  Nat.add ec53842_1252_1_8580 ec53842_1252_1_7299

@[reducible] noncomputable def ec53842_1252_1_10047 :
    Nat :=
  Nat.add ec53842_1252_1_7011 ec53842_1252_1_8681

@[reducible] noncomputable def ec53842_1252_1_10048 :
    Nat :=
  Nat.add ec53842_1252_1_3963 ec53842_1252_1_9563

@[reducible] noncomputable def ec53842_1252_1_10049 :
    Nat :=
  ec53842_1252_1_43 ec53842_1252_1_10020

@[reducible] noncomputable def ec53842_1252_1_10050 :
    Nat :=
  ec53842_1252_1_146 ec53842_1252_1_10012

@[reducible] noncomputable def ec53842_1252_1_10051 :
    Nat :=
  Nat.add ec53842_1252_1_4158 ec53842_1252_1_9524

@[reducible] noncomputable def ec53842_1252_1_10052 :
    Nat :=
  Nat.add ec53842_1252_1_7425 ec53842_1252_1_8569

@[reducible] noncomputable def ec53842_1252_1_10053 :
    Nat :=
  ec53842_1252_1_297 ec53842_1252_1_10016

@[reducible] noncomputable def ec53842_1252_1_10054 :
    Nat :=
  ec53842_1252_1_321 ec53842_1252_1_10007

@[reducible] noncomputable def ec53842_1252_1_10055 :
    Nat :=
  ec53842_1252_1_248 ec53842_1252_1_10015

@[reducible] noncomputable def ec53842_1252_1_10056 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 74)) ec53842_1252_1_10014

@[reducible] noncomputable def ec53842_1252_1_10057 :
    Nat :=
  ec53842_1252_1_185 ec53842_1252_1_10010

@[reducible] noncomputable def ec53842_1252_1_10058 :
    Nat :=
  ec53842_1252_1_146 ec53842_1252_1_10013

@[reducible] noncomputable def ec53842_1252_1_10059 :
    Nat :=
  ec53842_1252_1_287 ec53842_1252_1_10021

@[reducible] noncomputable def ec53842_1252_1_10060 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 39427275489279574)) ec53842_1252_1_10018

@[reducible] noncomputable def ec53842_1252_1_10061 :
    Nat :=
  Nat.add ec53842_1252_1_7685 ec53842_1252_1_8441

@[reducible] noncomputable def ec53842_1252_1_10062 :
    Nat :=
  Nat.add ec53842_1252_1_7723 ec53842_1252_1_8328

@[reducible] noncomputable def ec53842_1252_1_10063 :
    Nat :=
  Nat.add ec53842_1252_1_8613 ec53842_1252_1_7342

@[reducible] noncomputable def ec53842_1252_1_10064 :
    Nat :=
  Nat.add ec53842_1252_1_7003 ec53842_1252_1_8761

@[reducible] noncomputable def ec53842_1252_1_10065 :
    Nat :=
  Nat.add ec53842_1252_1_6417 ec53842_1252_1_9025

@[reducible] noncomputable def ec53842_1252_1_10066 :
    Nat :=
  Nat.add ec53842_1252_1_7883 ec53842_1252_1_8236

@[reducible] noncomputable def ec53842_1252_1_10067 :
    Nat :=
  Nat.add ec53842_1252_1_8153 ec53842_1252_1_8002

@[reducible] noncomputable def ec53842_1252_1_10068 :
    Nat :=
  Nat.add ec53842_1252_1_8207 ec53842_1252_1_7920

@[reducible] noncomputable def ec53842_1252_1_10069 :
    Nat :=
  Nat.add ec53842_1252_1_6797 ec53842_1252_1_8875

@[reducible] noncomputable def ec53842_1252_1_10070 :
    Nat :=
  Nat.add ec53842_1252_1_7606 ec53842_1252_1_8447

@[reducible] noncomputable def ec53842_1252_1_10071 :
    Nat :=
  Nat.add ec53842_1252_1_6076 ec53842_1252_1_9133

@[reducible] noncomputable def ec53842_1252_1_10072 :
    Nat :=
  Nat.add ec53842_1252_1_6700 ec53842_1252_1_8919

@[reducible] noncomputable def ec53842_1252_1_10073 :
    Nat :=
  Nat.add ec53842_1252_1_7976 ec53842_1252_1_8146

@[reducible] noncomputable def ec53842_1252_1_10074 :
    Nat :=
  Nat.add ec53842_1252_1_5782 ec53842_1252_1_9195

@[reducible] noncomputable def ec53842_1252_1_10075 :
    Nat :=
  Nat.add ec53842_1252_1_8878 ec53842_1252_1_6786

@[reducible] noncomputable def ec53842_1252_1_10076 :
    Nat :=
  Nat.add ec53842_1252_1_6226 ec53842_1252_1_9075

@[reducible] noncomputable def ec53842_1252_1_10078 :
    Nat :=
  ec53842_1252_1_286 ec53842_1252_1_10044

@[reducible] noncomputable def ec53842_1252_1_10079 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 183500799)) ec53842_1252_1_10046

@[reducible] noncomputable def ec53842_1252_1_10080 :
    Nat :=
  ec53842_1252_1_251 ec53842_1252_1_10047

@[reducible] noncomputable def ec53842_1252_1_10081 :
    Nat :=
  ec53842_1252_1_104 ec53842_1252_1_10034

@[reducible] noncomputable def ec53842_1252_1_10082 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 44)) ec53842_1252_1_10037

@[reducible] noncomputable def ec53842_1252_1_10083 :
    Nat :=
  ec53842_1252_1_151 ec53842_1252_1_10041

@[reducible] noncomputable def ec53842_1252_1_10084 :
    Nat :=
  ec53842_1252_1_104 ec53842_1252_1_10039

@[reducible] noncomputable def ec53842_1252_1_10086 :
    Nat :=
  Nat.add ec53842_1252_1_6382 ec53842_1252_1_9090

@[reducible] noncomputable def ec53842_1252_1_10087 :
    Nat :=
  Nat.add ec53842_1252_1_6023 ec53842_1252_1_9179

@[reducible] noncomputable def ec53842_1252_1_10088 :
    Nat :=
  Nat.add ec53842_1252_1_7780 ec53842_1252_1_8440

@[reducible] noncomputable def ec53842_1252_1_10089 :
    Nat :=
  Nat.add ec53842_1252_1_8051 ec53842_1252_1_8126

@[reducible] noncomputable def ec53842_1252_1_10090 :
    Nat :=
  Nat.add ec53842_1252_1_8457 ec53842_1252_1_7697

@[reducible] noncomputable def ec53842_1252_1_10091 :
    Nat :=
  Nat.add ec53842_1252_1_6531 ec53842_1252_1_9029

@[reducible] noncomputable def ec53842_1252_1_10092 :
    Nat :=
  Nat.add ec53842_1252_1_8379 ec53842_1252_1_7863

@[reducible] noncomputable def ec53842_1252_1_10093 :
    Nat :=
  Nat.add ec53842_1252_1_8055 ec53842_1252_1_8128

@[reducible] noncomputable def ec53842_1252_1_10094 :
    Nat :=
  Nat.add ec53842_1252_1_8300 ec53842_1252_1_7904

@[reducible] noncomputable def ec53842_1252_1_10095 :
    Nat :=
  Nat.add ec53842_1252_1_8280 ec53842_1252_1_7901

@[reducible] noncomputable def ec53842_1252_1_10096 :
    Nat :=
  Nat.add ec53842_1252_1_8955 ec53842_1252_1_6731

@[reducible] noncomputable def ec53842_1252_1_10097 :
    Nat :=
  Nat.add ec53842_1252_1_8082 ec53842_1252_1_8152

@[reducible] noncomputable def ec53842_1252_1_10098 :
    Nat :=
  Nat.add ec53842_1252_1_6879 ec53842_1252_1_8896

@[reducible] noncomputable def ec53842_1252_1_10099 :
    Nat :=
  Nat.add ec53842_1252_1_8798 ec53842_1252_1_7113

@[reducible] noncomputable def ec53842_1252_1_10100 :
    Nat :=
  Nat.add ec53842_1252_1_8445 ec53842_1252_1_7714

@[reducible] noncomputable def ec53842_1252_1_10101 :
    Nat :=
  ec53842_1252_1_131 ec53842_1252_1_10064

@[reducible] noncomputable def ec53842_1252_1_10102 :
    Nat :=
  ec53842_1252_1_184 ec53842_1252_1_10069

@[reducible] noncomputable def ec53842_1252_1_10103 :
    Nat :=
  ec53842_1252_1_304 ec53842_1252_1_10072

@[reducible] noncomputable def ec53842_1252_1_10104 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 24036497835517034070487859199)) ec53842_1252_1_10062

@[reducible] noncomputable def ec53842_1252_1_10105 :
    Nat :=
  ec53842_1252_1_295 ec53842_1252_1_10067

@[reducible] noncomputable def ec53842_1252_1_10106 :
    Nat :=
  ec53842_1252_1_116 ec53842_1252_1_10076

@[reducible] noncomputable def ec53842_1252_1_10107 :
    Nat :=
  ec53842_1252_1_295 ec53842_1252_1_10073

@[reducible] noncomputable def ec53842_1252_1_10108 :
    Nat :=
  ec53842_1252_1_36 ec53842_1252_1_10075

@[reducible] noncomputable def ec53842_1252_1_10109 :
    Nat :=
  ec53842_1252_1_175 ec53842_1252_1_10061

@[reducible] noncomputable def ec53842_1252_1_10110 :
    Nat :=
  ec53842_1252_1_287 ec53842_1252_1_10074

@[reducible] noncomputable def ec53842_1252_1_10111 :
    Nat :=
  ec53842_1252_1_43 ec53842_1252_1_10071

@[reducible] noncomputable def ec53842_1252_1_10112 :
    Nat :=
  Nat.add ec53842_1252_1_9335 ec53842_1252_1_5618

@[reducible] noncomputable def ec53842_1252_1_10113 :
    Nat :=
  Nat.add ec53842_1252_1_8087 ec53842_1252_1_8181

@[reducible] noncomputable def ec53842_1252_1_10114 :
    Nat :=
  Nat.add ec53842_1252_1_7128 ec53842_1252_1_8857

@[reducible] noncomputable def ec53842_1252_1_10115 :
    Nat :=
  Nat.add ec53842_1252_1_6933 ec53842_1252_1_8926

@[reducible] noncomputable def ec53842_1252_1_10116 :
    Nat :=
  Nat.add ec53842_1252_1_5836 ec53842_1252_1_9278

@[reducible] noncomputable def ec53842_1252_1_10117 :
    Nat :=
  Nat.add ec53842_1252_1_8213 ec53842_1252_1_8075

@[reducible] noncomputable def ec53842_1252_1_10118 :
    Nat :=
  Nat.add ec53842_1252_1_8024 ec53842_1252_1_8234

@[reducible] noncomputable def ec53842_1252_1_10119 :
    Nat :=
  Nat.add ec53842_1252_1_6960 ec53842_1252_1_8907

@[reducible] noncomputable def ec53842_1252_1_10120 :
    Nat :=
  Nat.add ec53842_1252_1_7531 ec53842_1252_1_8594

@[reducible] noncomputable def ec53842_1252_1_10121 :
    Nat :=
  Nat.add ec53842_1252_1_8066 ec53842_1252_1_8197

@[reducible] noncomputable def ec53842_1252_1_10122 :
    Nat :=
  Nat.add ec53842_1252_1_5852 ec53842_1252_1_9275

@[reducible] noncomputable def ec53842_1252_1_10123 :
    Nat :=
  ec53842_1252_1_104 ec53842_1252_1_10094

@[reducible] noncomputable def ec53842_1252_1_10124 :
    Nat :=
  ec53842_1252_1_184 ec53842_1252_1_10096

@[reducible] noncomputable def ec53842_1252_1_10125 :
    Nat :=
  Nat.add ec53842_1252_1_7806 ec53842_1252_1_8493

@[reducible] noncomputable def ec53842_1252_1_10126 :
    Nat :=
  ec53842_1252_1_98 ec53842_1252_1_10093

@[reducible] noncomputable def ec53842_1252_1_10127 :
    Nat :=
  ec53842_1252_1_21 ec53842_1252_1_10086

@[reducible] noncomputable def ec53842_1252_1_10128 :
    Nat :=
  ec53842_1252_1_151 ec53842_1252_1_10092

@[reducible] noncomputable def ec53842_1252_1_10129 :
    Nat :=
  Nat.add ec53842_1252_1_6415 ec53842_1252_1_9121

@[reducible] noncomputable def ec53842_1252_1_10130 :
    Nat :=
  ec53842_1252_1_152 ec53842_1252_1_10088

@[reducible] noncomputable def ec53842_1252_1_10131 :
    Nat :=
  Nat.add ec53842_1252_1_6422 ec53842_1252_1_9117

@[reducible] noncomputable def ec53842_1252_1_10132 :
    Nat :=
  ec53842_1252_1_127 ec53842_1252_1_10089

@[reducible] noncomputable def ec53842_1252_1_10133 :
    Nat :=
  ec53842_1252_1_43 ec53842_1252_1_10095

@[reducible] noncomputable def ec53842_1252_1_10134 :
    Nat :=
  Nat.add ec53842_1252_1_8135 ec53842_1252_1_8220

@[reducible] noncomputable def ec53842_1252_1_10135 :
    Nat :=
  Nat.add ec53842_1252_1_7155 ec53842_1252_1_8882

@[reducible] noncomputable def ec53842_1252_1_10136 :
    Nat :=
  Nat.add ec53842_1252_1_8216 ec53842_1252_1_8143

@[reducible] noncomputable def ec53842_1252_1_10137 :
    Nat :=
  Nat.add ec53842_1252_1_8272 ec53842_1252_1_8042

@[reducible] noncomputable def ec53842_1252_1_10138 :
    Nat :=
  Nat.add ec53842_1252_1_8163 ec53842_1252_1_8187

@[reducible] noncomputable def ec53842_1252_1_10139 :
    Nat :=
  Nat.add ec53842_1252_1_7021 ec53842_1252_1_8936

@[reducible] noncomputable def ec53842_1252_1_10140 :
    Nat :=
  Nat.add ec53842_1252_1_8229 ec53842_1252_1_8132

@[reducible] noncomputable def ec53842_1252_1_10141 :
    Nat :=
  Nat.add ec53842_1252_1_8150 ec53842_1252_1_8221

@[reducible] noncomputable def ec53842_1252_1_10142 :
    Nat :=
  Nat.add ec53842_1252_1_8334 ec53842_1252_1_8003

@[reducible] noncomputable def ec53842_1252_1_10143 :
    Nat :=
  Nat.add ec53842_1252_1_6949 ec53842_1252_1_8972

@[reducible] noncomputable def ec53842_1252_1_10144 :
    Nat :=
  Nat.add ec53842_1252_1_7080 ec53842_1252_1_8924

@[reducible] noncomputable def ec53842_1252_1_10145 :
    Nat :=
  Nat.add ec53842_1252_1_8519 ec53842_1252_1_7794

@[reducible] noncomputable def ec53842_1252_1_10146 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 74547224)) ec53842_1252_1_10120

@[reducible] noncomputable def ec53842_1252_1_10147 :
    Nat :=
  ec53842_1252_1_287 ec53842_1252_1_10117

@[reducible] noncomputable def ec53842_1252_1_10148 :
    Nat :=
  ec53842_1252_1_198 ec53842_1252_1_10119

@[reducible] noncomputable def ec53842_1252_1_10149 :
    Nat :=
  ec53842_1252_1_116 ec53842_1252_1_10122

@[reducible] noncomputable def ec53842_1252_1_10150 :
    Nat :=
  Nat.add ec53842_1252_1_5323 ec53842_1252_1_9424

@[reducible] noncomputable def ec53842_1252_1_10151 :
    Nat :=
  ec53842_1252_1_230 ec53842_1252_1_10121

@[reducible] noncomputable def ec53842_1252_1_10152 :
    Nat :=
  Nat.add ec53842_1252_1_5772 ec53842_1252_1_9358

@[reducible] noncomputable def ec53842_1252_1_10153 :
    Nat :=
  ec53842_1252_1_289 ec53842_1252_1_10115

@[reducible] noncomputable def ec53842_1252_1_10154 :
    Nat :=
  ec53842_1252_1_116 ec53842_1252_1_10116

@[reducible] noncomputable def ec53842_1252_1_10155 :
    Nat :=
  Nat.add ec53842_1252_1_8117 ec53842_1252_1_8304

@[reducible] noncomputable def ec53842_1252_1_10156 :
    Nat :=
  Nat.add ec53842_1252_1_6970 ec53842_1252_1_9005

@[reducible] noncomputable def ec53842_1252_1_10157 :
    Nat :=
  Nat.add ec53842_1252_1_8324 ec53842_1252_1_8075

@[reducible] noncomputable def ec53842_1252_1_10158 :
    Nat :=
  Nat.add ec53842_1252_1_8934 ec53842_1252_1_7203

@[reducible] noncomputable def ec53842_1252_1_10159 :
    Nat :=
  Nat.add ec53842_1252_1_6644 ec53842_1252_1_9109

@[reducible] noncomputable def ec53842_1252_1_10160 :
    Nat :=
  Nat.add ec53842_1252_1_8164 ec53842_1252_1_8261

@[reducible] noncomputable def ec53842_1252_1_10161 :
    Nat :=
  Nat.add ec53842_1252_1_6968 ec53842_1252_1_9006

@[reducible] noncomputable def ec53842_1252_1_10162 :
    Nat :=
  Nat.add ec53842_1252_1_6024 ec53842_1252_1_9311

@[reducible] noncomputable def ec53842_1252_1_10163 :
    Nat :=
  Nat.add ec53842_1252_1_7701 ec53842_1252_1_8610

@[reducible] noncomputable def ec53842_1252_1_10164 :
    Nat :=
  Nat.add ec53842_1252_1_8814 ec53842_1252_1_7419

@[reducible] noncomputable def ec53842_1252_1_10165 :
    Nat :=
  Nat.add ec53842_1252_1_8000 ec53842_1252_1_8409

@[reducible] noncomputable def ec53842_1252_1_10166 :
    Nat :=
  Nat.add ec53842_1252_1_8208 ec53842_1252_1_8179

@[reducible] noncomputable def ec53842_1252_1_10167 :
    Nat :=
  Nat.add ec53842_1252_1_8059 ec53842_1252_1_8369

@[reducible] noncomputable def ec53842_1252_1_10168 :
    Nat :=
  Nat.add ec53842_1252_1_6523 ec53842_1252_1_9166

@[reducible] noncomputable def ec53842_1252_1_10169 :
    Nat :=
  Nat.add ec53842_1252_1_7349 ec53842_1252_1_8831

@[reducible] noncomputable def ec53842_1252_1_10170 :
    Nat :=
  Nat.add ec53842_1252_1_8818 ec53842_1252_1_7372

@[reducible] noncomputable def ec53842_1252_1_10171 :
    Nat :=
  Nat.add ec53842_1252_1_8222 ec53842_1252_1_8194

@[reducible] noncomputable def ec53842_1252_1_10172 :
    Nat :=
  Nat.add ec53842_1252_1_7223 ec53842_1252_1_8895

@[reducible] noncomputable def ec53842_1252_1_10173 :
    Nat :=
  Nat.add ec53842_1252_1_8151 ec53842_1252_1_8263

@[reducible] noncomputable def ec53842_1252_1_10174 :
    Nat :=
  Nat.add ec53842_1252_1_7430 ec53842_1252_1_8796

@[reducible] noncomputable def ec53842_1252_1_10175 :
    Nat :=
  Nat.add ec53842_1252_1_9042 ec53842_1252_1_6787

@[reducible] noncomputable def ec53842_1252_1_10176 :
    Nat :=
  Nat.add ec53842_1252_1_9531 ec53842_1252_1_5044

@[reducible] noncomputable def ec53842_1252_1_10177 :
    Nat :=
  ec53842_1252_1_80 ec53842_1252_1_10140

@[reducible] noncomputable def ec53842_1252_1_10178 :
    Nat :=
  ec53842_1252_1_291 ec53842_1252_1_10142

@[reducible] noncomputable def ec53842_1252_1_10179 :
    Nat :=
  Nat.add ec53842_1252_1_8349 ec53842_1252_1_8113

@[reducible] noncomputable def ec53842_1252_1_10180 :
    Nat :=
  ec53842_1252_1_173 ec53842_1252_1_10135

@[reducible] noncomputable def ec53842_1252_1_10181 :
    Nat :=
  ec53842_1252_1_81 ec53842_1252_1_10139

@[reducible] noncomputable def ec53842_1252_1_10182 :
    Nat :=
  ec53842_1252_1_104 ec53842_1252_1_10138

@[reducible] noncomputable def ec53842_1252_1_10183 :
    Nat :=
  ec53842_1252_1_43 ec53842_1252_1_10134

@[reducible] noncomputable def ec53842_1252_1_10184 :
    Nat :=
  ec53842_1252_1_81 ec53842_1252_1_10144

@[reducible] noncomputable def ec53842_1252_1_10185 :
    Nat :=
  ec53842_1252_1_43 ec53842_1252_1_10136

@[reducible] noncomputable def ec53842_1252_1_10186 :
    Nat :=
  ec53842_1252_1_98 ec53842_1252_1_10141

@[reducible] noncomputable def ec53842_1252_1_10187 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 375835852799)) ec53842_1252_1_10137

@[reducible] noncomputable def ec53842_1252_1_10188 :
    Nat :=
  Nat.add ec53842_1252_1_8182 ec53842_1252_1_8257

@[reducible] noncomputable def ec53842_1252_1_10189 :
    Nat :=
  Nat.add ec53842_1252_1_7089 ec53842_1252_1_8993

@[reducible] noncomputable def ec53842_1252_1_10190 :
    Nat :=
  Nat.add ec53842_1252_1_8282 ec53842_1252_1_8220

@[reducible] noncomputable def ec53842_1252_1_10191 :
    Nat :=
  Nat.add ec53842_1252_1_8651 ec53842_1252_1_7789

@[reducible] noncomputable def ec53842_1252_1_10192 :
    Nat :=
  Nat.add ec53842_1252_1_6387 ec53842_1252_1_9237

@[reducible] noncomputable def ec53842_1252_1_10193 :
    Nat :=
  Nat.add ec53842_1252_1_8426 ec53842_1252_1_8093

@[reducible] noncomputable def ec53842_1252_1_10194 :
    Nat :=
  Nat.add ec53842_1252_1_8029 ec53842_1252_1_8456

@[reducible] noncomputable def ec53842_1252_1_10195 :
    Nat :=
  Nat.add ec53842_1252_1_6863 ec53842_1252_1_9074

@[reducible] noncomputable def ec53842_1252_1_10196 :
    Nat :=
  Nat.add ec53842_1252_1_7291 ec53842_1252_1_8923

@[reducible] noncomputable def ec53842_1252_1_10197 :
    Nat :=
  Nat.add ec53842_1252_1_8131 ec53842_1252_1_8338

@[reducible] noncomputable def ec53842_1252_1_10198 :
    Nat :=
  ec53842_1252_1_247 ec53842_1252_1_10156

@[reducible] noncomputable def ec53842_1252_1_10199 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 684510520174182399)) ec53842_1252_1_10161

@[reducible] noncomputable def ec53842_1252_1_10200 :
    Nat :=
  ec53842_1252_1_1 ec53842_1252_1_10157

@[reducible] noncomputable def ec53842_1252_1_10201 :
    Nat :=
  ec53842_1252_1_50 ec53842_1252_1_10167

@[reducible] noncomputable def ec53842_1252_1_10202 :
    Nat :=
  ec53842_1252_1_291 ec53842_1252_1_10173

@[reducible] noncomputable def ec53842_1252_1_10203 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 438086664191999)) ec53842_1252_1_10166

@[reducible] noncomputable def ec53842_1252_1_10204 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 716799)) ec53842_1252_1_10164

@[reducible] noncomputable def ec53842_1252_1_10205 :
    Nat :=
  ec53842_1252_1_26 ec53842_1252_1_10158

@[reducible] noncomputable def ec53842_1252_1_10206 :
    Nat :=
  Nat.add ec53842_1252_1_6541 ec53842_1252_1_9191

@[reducible] noncomputable def ec53842_1252_1_10207 :
    Nat :=
  ec53842_1252_1_290 ec53842_1252_1_10169

@[reducible] noncomputable def ec53842_1252_1_10208 :
    Nat :=
  Nat.add ec53842_1252_1_6538 ec53842_1252_1_9182

@[reducible] noncomputable def ec53842_1252_1_10209 :
    Nat :=
  ec53842_1252_1_154 ec53842_1252_1_10165

@[reducible] noncomputable def ec53842_1252_1_10210 :
    Nat :=
  ec53842_1252_1_1 ec53842_1252_1_10168

@[reducible] noncomputable def ec53842_1252_1_10211 :
    Nat :=
  ec53842_1252_1_67 ec53842_1252_1_10160

@[reducible] noncomputable def ec53842_1252_1_10212 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 14355223812243455999)) ec53842_1252_1_10171

@[reducible] noncomputable def ec53842_1252_1_10213 :
    Nat :=
  Nat.add ec53842_1252_1_7522 ec53842_1252_1_8857

@[reducible] noncomputable def ec53842_1252_1_10214 :
    Nat :=
  Nat.add ec53842_1252_1_8371 ec53842_1252_1_8185

@[reducible] noncomputable def ec53842_1252_1_10215 :
    Nat :=
  Nat.add ec53842_1252_1_8370 ec53842_1252_1_8198

@[reducible] noncomputable def ec53842_1252_1_10216 :
    Nat :=
  Nat.add ec53842_1252_1_7088 ec53842_1252_1_9040

@[reducible] noncomputable def ec53842_1252_1_10217 :
    Nat :=
  Nat.add ec53842_1252_1_7329 ec53842_1252_1_8946

@[reducible] noncomputable def ec53842_1252_1_10218 :
    Nat :=
  Nat.add ec53842_1252_1_8995 ec53842_1252_1_7144

@[reducible] noncomputable def ec53842_1252_1_10219 :
    Nat :=
  Nat.add ec53842_1252_1_9039 ec53842_1252_1_7060

@[reducible] noncomputable def ec53842_1252_1_10220 :
    Nat :=
  Nat.add ec53842_1252_1_8980 ec53842_1252_1_7324

@[reducible] noncomputable def ec53842_1252_1_10221 :
    Nat :=
  ec53842_1252_1_287 ec53842_1252_1_10189

@[reducible] noncomputable def ec53842_1252_1_10222 :
    Nat :=
  ec53842_1252_1_107 ec53842_1252_1_10190

@[reducible] noncomputable def ec53842_1252_1_10223 :
    Nat :=
  Nat.add ec53842_1252_1_7876 ec53842_1252_1_8632

@[reducible] noncomputable def ec53842_1252_1_10224 :
    Nat :=
  ec53842_1252_1_127 ec53842_1252_1_10188

@[reducible] noncomputable def ec53842_1252_1_10225 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 293601279)) ec53842_1252_1_10197

@[reducible] noncomputable def ec53842_1252_1_10226 :
    Nat :=
  Nat.add ec53842_1252_1_8729 ec53842_1252_1_7776

@[reducible] noncomputable def ec53842_1252_1_10227 :
    Nat :=
  ec53842_1252_1_290 ec53842_1252_1_10192

@[reducible] noncomputable def ec53842_1252_1_10228 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 24051816856551423)) ec53842_1252_1_10196

@[reducible] noncomputable def ec53842_1252_1_10229 :
    Nat :=
  ec53842_1252_1_43 ec53842_1252_1_10193

@[reducible] noncomputable def ec53842_1252_1_10230 :
    Nat :=
  Nat.add ec53842_1252_1_8289 ec53842_1252_1_8337

end Engine

end OAI.NumberTheory.Transcendence.LoopD
end

section
-- module Solutions.OAIQ840LP.Transcendence_Tensor_Sensor_Gate
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.isAlgebraic_algebraicClosure_rat _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Sensor gates

This is the interface format for a **single-gate** variant of §S
of paper 1. The state (A to C) and memory (W to B) are just matrix
indices. Restrictions correspond to local changes at each port; they
include rectangular restrictions and are not required unitary or even
norm-bounded.

The ideal target has idle and two exchange wires as well as a read
operation. It has no catalyst in this format: a separate linear lift
will convert it to a product of planar shared labels, using an auxiliary
catalyst and wiring. Thus all finite-precision criteria can be formulated
on the gates themselves, independently of the catalyst.

Sizes in this interface are measured in bits (`Real.logb 2`).
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Sensor

variable {p q : Ports} {K : Type}

namespace Target

variable (t : Target)

/-- Sufficient numerical hypotheses. C is a dimension slack in bits,
R controls all excess prices over the baseline needed in the obstruction,
L controls format sizes in bits. -/
structure Valid : Prop where
  idle : Nonempty t.I
  read : Nonempty t.X
  swap : Nonempty t.Y
  inj_left (w) : Function.Injective (fun x => t.add x w)
  inj_right (x) : Function.Injective (t.add x)
  expansion : t.bitZ ≤ t.bitX + t.C
  slope_pos : 0 < t.γ
  slope : t.γ ≤ 1/10
  cells : 0 ≤ t.ν
  slants : 0 ≤ t.τ
  slack : 10 ≤ t.C
  gap : 1000 * t.C ≤ t.γ * (t.bitX + 2 * t.bitY - t.ν - 2 * t.τ)
  slack_le : t.C ≤ t.R
  excess : t.γ * t.M ≤ t.R
  excess_le : t.R ≤ t.L
  state : t.N ≤ t.L
  catalyst : (Fintype.card t.X : ℝ) ≤ t.L

end Target

end OAI.NumberTheory.Transcendence.Tensor.Sensor
end
end
end

section
-- module Solutions.OAIQ840LP.Transcendence_Tensor_Sensor_Game
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.isAlgebraic_algebraicClosure_rat _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Single-gate arithmetic sensor interface

Finite, explicit, game-like variant of P1 §S. A game consists of a `defeated`
predicate on gates (of arbitrary finite sizes) satisfying some closure rules.
The sensor principle is the existence of such a predicate capturing cheap cell sums
yet incompatible with approximating a target.

This formulation avoids global recursion and any need to enumerate all branches or
manage angular limits. A game handles data at every place. Transfer can be invoked
on the fly; stop gauges are just another free move.

* The gate coefficients range over characteristic-zero fields.
* `defeated t r M`: think of `t ∈ [0,1]` as transfer budget **already spent**,
  and `r` an absolute rank tolerance. Larger `t, r` make this a stronger proposition.
* `step` is the paid move; to defeat an algebraic gate it suffices to come close
  (at enough embeddings, possibly to different precisions) to gates at those places
  known defeated.
* Heights and precisions use **natural logs**.
* Sizes of raw ports, norms of gauges, number of possible continuations and algebraic degrees
  don't enter the cost.

There is deliberately no rule about individual prices, asymptotic ensembles or powers.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Sensor

open MatrixApprox Arith Arith.Emb

class SensorPrinciple : Prop where
  defender (s : Target) : s.Valid → Nonempty (Defender s)

end OAI.NumberTheory.Transcendence.Tensor.Sensor
end
end
end

section
-- module Solutions.OAIQ840LP.Transcendence_Mobile_Endpoint
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.isAlgebraic_algebraicClosure_rat _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Joint to rectangular endpoint degrees

This is the only change of gate format in the mobile obstruction.
We switch to separated degrees because the compiler strategy allows
independent port actions (and not general actions involving the memory).
Our gauge actions descend, in the appropriate direction, to the separated
degrees.

We use the convenience predicate `Down` on *joint* matrices. It senses
the Strategy applied to the formatted gate (passing to rectangular
degrees, transposing, and placing the memory).
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Mobile.Layout

open Matrix
open scoped Kronecker
open PolyAction Rect
open Real (exp)
open MumfordTate.L (layout)
open Compiler MatrixApprox Tensor.Sensor

variable (e : Layout)

variable (R : Type) [CommRing R]

abbrev ports : Ports := ⟨e.State e.edge, e.M e.edge, e.State e.deg, e.M e.deg⟩

/-! ## Endpoint transformations -/

/-! ## Defeat predicate -/

end OAI.NumberTheory.Transcendence.Mobile.Layout
end
end
end

section
-- module Solutions.OAIQ840LP.Transcendence_Mobile_Scales
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.isAlgebraic_algebraicClosure_rat _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Scale comparisons, format estimates and terminal compilation -/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Mobile.Layout

open Matrix
open PolyAction MatrixApprox Compiler
open Real (exp log)

variable (e : Layout) [Big e]

/-! ## Rank losses -/

/-- Cost in rank for one set of instruction approximations. -/
def chip : ℝ := e.recipe.length * e.dust

/-! ## Precision costs at the sample scale -/

/-- Generous log bound for samples, controls and gauges. -/
def cap : ℝ := (e.k:ℝ)^3 * e.ℓ

/-! ## Terminal compilation -/

end OAI.NumberTheory.Transcendence.Mobile.Layout
end
end
end

section
-- module Solutions.OAIQ840LP.Transcendence_Tensor_Robust_Spec
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.isAlgebraic_algebraicClosure_rat _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Robust label-price obstruction

Shared tensor input for arithmetic transfer in the six papers.
This interface is a qualitative (asymptotic) version of the
modular-approximation bound for shared labels (Theorem 6.4 of
the robust Euclidean paper), for the labels we need (wires and
triples), with an ℓ¹ hypothesis.

`TP` is our upper-bound predicate. We prove directly that
asymptotic discounts as below are impossible, without having to
choose one universal price function.
-/

section

namespace OAI.NumberTheory.Transcendence.Tensor

/-- No discounted approximations with small ℓ¹ error and expensive
but highly divisible residual.

The archimedean tolerance shrinks exponentially in the tensor power `n`.
`Z` pays a denominator cost of `u` bits per copy but is cheaper by `g` per
copy. `D` allows overhead `h` per copy, but with divisibility by `v` bits per
copy. The hypothesis says even after paying that overhead on just enough
copies to offset the denominators, the total price would still have a
strict discount. -/
class RobustPrice : Prop where
  obstruction {X : Type} [Fintype X] {L : Layout Plane X}
    {Y : X → ℂ} {w : ℝ} (hY : IsTarget L Y w)
    {u v : ℕ} {g h : ℝ} (hg : 0 < g) (hh : 0 ≤ h)
    (hgap : u * h < v * g) :
    ∀ᶠ n : ℕ in Filter.atTop,
      ¬ ∃ Z D : (Fin n → X) → ℂ,
        TP (L.pow n) Z ((w - g) * n) ∧
        TP (L.pow n) D ((w + h) * n) ∧
        (∀ x, ∃ c : ℤ, Z x = (c : ℂ) / 2^(u*n)) ∧
        (∀ x, ∃ c : ℤ, D x = (2 : ℂ)^(v*n) * c) ∧
        ∑ x, ‖tpow Y n x - Z x - D x‖ ≤ ((2 : ℝ)^n)⁻¹

end OAI.NumberTheory.Transcendence.Tensor
end
end

section
-- module Solutions.OAIQ840LP.Transcendence_Tensor_Dual_LaurentSpec
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.isAlgebraic_algebraicClosure_rat _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroCompletedAt _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_qPart _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Multiplicity obstruction with Laurent lifts

A generalization of `Multiplicity` to lifting maps with monomial
entries of possibly negative degree. The lift of the raw target
must involve only nonnegative degrees, with a shared-label tensor
as constant coefficient. Other tensors are priced via evaluation
after lifting.

We only need monomials here. This supports lifting constructions
using catalyst labels and degeneration.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Dual

class LaurentMultiplicity : Prop where
  lift {I X : Type} [Finite I] {L : Layout Plane X}
      {E : LaurentLift I X} {Y : I → ℤ} {w : ℝ}
      (hdeg : ∀ x, E.degree x < 0 → E.sign x * Y (E.row x) = 0)
      (hY : IsTarget L (E.leading fun i => Y i) w)
      (hwidth : Width L.supp 100)
      {B h g d θ : ℝ} (hB : 100 ≤ B)
      (hI : (Nat.card I : ℝ) ≤ (2 : ℝ) ^ B)
      (hX : (Nat.card X : ℝ) ≤ (2 : ℝ) ^ B)
      (hg : 0 < g) (hgd : g ≤ d) (hd : 1 ≤ d) (hdh : d ≤ h)
      (hexpensive : ∀ T : I → ℂ, E.Price L T (w + h))
      (hθ : 0 ≤ θ) (hθ' : θ ≤ 1/2)
      (hrate : 2 * d * θ + 400 * √θ ≤ g / 2) :
    ∀ᶠ n : ℕ in Filter.atTop, ∃ f : (Fin n → I) → ℤ,
      (∀ i, |(f i : ℝ)| ≤ (2 : ℝ) ^ (10^6 * B * h/g * n)) ∧
      splitDot f 0 Y Y ≠ 0 ∧
      ∀ a b : I → qbar, Atom (E.Price L) B (w-g) a →
        Atom (E.Price L) B (w+d) b → PairVanishes f θ a b

end OAI.NumberTheory.Transcendence.Tensor.Dual
end
end
end

section
-- module Solutions.OAIQ840LP.Transcendence_Tensor_Dual_Multiplicity
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.isAlgebraic_algebraicClosure_rat _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Building the probe; multiplicity obstruction

This assembles the arithmetic probe from two ingredients:

* A robust tensor-price lower bound forbids approximating the target
  power by (i) an integer point of the cheaply generated symmetric span,
  divided by a large power of two, plus (ii) an integer multiple of a
  much larger power of two.
* Real lattice separation, with the atom argument of `Separation`,
  dualizes this to give a small integral vanishing probe.

Symmetry is essential to control the prices of both (i) and (ii);
indeed (ii) would also have to be symmetric. Span compression
(`Symmetric`) prices the lift of any raw symmetric tensor by
charging, up to lower-order terms, the number of copies times the
single-copy expensive price; and likewise for the cheap span.

This applies even with Laurent lifts. The key is to lift the putative
raw approximation to degree-sensitive tensor coordinates, extracting
degree zero. The extracted tensors to price are then (by interpolation)
still in the span of lifts evaluated at nonzero parameters, and we apply
span compression in those lifted formats. Mesh separation itself
is thus applied to raw tensors only.

Finally, pricing split powers at low order gives high-multiplicity
vanishing in one-copy coordinates.

# Inputs

This supplies assembly nodes `Multiplicity` and `LaurentMultiplicity`, from
`RobustPrice` and `Arith.TransferLaws`.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Dual

open Filter

variable {I X : Type} {L : Layout Plane X}
variable {E : LaurentLift I X} {n : ℕ}

/-! ## Extracting a Laurent coefficient by span -/

/-- The cheap-span test used by the probe (apart from symmetry). -/
def cheapTest (L : Layout Plane X) (E : LaurentLift I X) (w g : ℝ)
    (n : ℕ) (T : (Fin n → I) → ℂ) : Prop :=
  ∀ t, t ≠ 0 → TP (L.pow n) (E.power n t T) ((w - g/2)*n)

/-- Complex subspace used for separation. -/
def cheapSpan (L : Layout Plane X) (E : LaurentLift I X) (w g : ℝ)
    (n : ℕ) : Submodule ℂ ((Fin n → I) → ℂ) :=
  Submodule.span ℂ {T | IsSymmetric T ∧ cheapTest L E w g n T}

/-! ## Mesh obstruction -/

/-! ## Low-order split powers -/

end OAI.NumberTheory.Transcendence.Tensor.Dual
end
end

section
-- module Solutions.OAIQ840LP.Transcendence_Tensor_Robust_AmplifierSpec
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.isAlgebraic_algebraicClosure_rat _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Geometric amplifier: interface

We will amplify a fixed discount, including its two error exponents,
by packing many small copies of a target in the plane and extracting
macroscopic wires with negligible relative losses.

This file is the exact interface between geometry and the two-error
bookkeeping algebra. The geometry can operate solely with zero-one
relations and diagonal-support conditions.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Robust

open Classical

variable {X Z : Type}

/-- Amplification with the minimal confusability relation. -/
def HasAmplifiers : Prop :=
  ∀ {X : Type} {L : Layout Plane X} {Y : X → ℂ} {w : ℝ}, IsTarget L Y w →
    Amplifies L Y (Confusable fun x => Y x ≠ 0) w

end OAI.NumberTheory.Transcendence.Tensor.Robust
end
end
end

section
-- module Solutions.OAIQ840LP.Transcendence_Tensor_Robust_Labels
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.isAlgebraic_algebraicClosure_rat _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Books of labels

To build amplifiers we reduce to a convenient normal form of targets.
We want our input to consist purely of a number of triangle labels,
each with an additive alphabet. Wire inputs are handled by repeating
a leg.

We only care about the supports. The key relation is local embedding
bijective on supports, which lets us pull an amplifier back.

Then we do the packing of amplifiers for many labels together,
reducing the problem to a single grid routing statement.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Robust

variable {X Y Z : Type}
  {L : Layout Plane X} {M : Layout Plane Y} {N : Layout Plane Z}
  {T : X → ℂ} {U : Y → ℂ} {V : Z → ℂ}

namespace Label
variable (t : Label)

def layout : Layout Plane t.Index := Layout.triple t.x t.y t.z t.A

end Label

namespace Book
variable (b : Book)

def layout : Layout Plane b.Index := Layout.pi fun i => (b.lab i).layout

/-- Representable at cost `w`. -/
def Representable (L : Layout Plane X) (T : X → ℂ) (w : ℝ) : Prop :=
  ∃ b : Book, w = b.cost ∧ Nonempty (Embedding L T b.layout b.tensor)

end Book

/-! ## Packing grids

We will have a single-label amplifier using an R-by-R grid of inputs,
and producing R copies of fixed wires. Input placements have offsets
running through a grid adapted to the label triangle. We arrange a
product grid over all labels: along each slice we can run the amplifier
for that label, by taking the offsets from the other grids into account
as a translation.
-/

namespace Label

variable (t : Label)

/-- Can extract copies of `W` from an array at placements `f`. -/
def Extract (W : Wires Plane) (δ : ℝ)
    {U : Type} (f : U → Plane → Plane) (H : Type) [Fintype H] : Prop :=
  CanRoute (Layout.pi fun u => t.layout.map (f u))
    (fun x => ∀ u, t.tensor (x u) ≠ 0)
    (fun x y => ∀ u, t.tensor (x u - y u) ≠ 0)
    (Layout.pi fun _ : H => W.layout)
    (fun z => ∀ h, W.tensor ℂ (z h) ≠ 0)
    ((W.cost - t.cost + δ) * Fintype.card H)

/-- What we need of a single grid. -/
def HasGrid : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ C : ℝ, 0 ≤ C →
    ∃ W, ∀ᶠ R in Filter.atTop, ∀ o, ‖o‖ ≤ C →
      t.Extract W δ (t.place (R := R) o) (Fin R)

end Label

end OAI.NumberTheory.Transcendence.Tensor.Robust
end
end
end

section
-- module Solutions.OAIQ840LP.Transcendence_Tensor_Robust_Final
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.isAlgebraic_algebraicClosure_rat _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Robust label pricing

We finish the proof by pricing the triangular grid protocol.

## Roadmap

* `Spec`: theorem interface `RobustPrice`, for targets built from
  wire and triangle labels.
* `BlockSpec`: the upstream wire obstruction we use. This rules
  out modular approximation at unbounded precision (with arbitrarily
  small entropy) and with a saving in price.
* `AmplifierSpec`: the geometric interface. We use R times as
  many tiles as output copies; each tile is scaled down by R. We want
  to pass any price saving on tiles to the outputs, and meanwhile
  amplify both error exponents.
* `Table`, `TablePush`, `AmplifyPrice`: the error and price analysis.
  The row/column estimates let us use linear charges for the two
  exponents. This reduces the problem entirely to the geometric interface.
* `Labels`: packs single-label grid constructions into full amplifiers.
* `Grid`: triangular grid routing by discrete integration (and
  reference for the inspiration).
* Here: an R-by-R grid transmits along R wires in each of four families.
  The grid lies in a bounded patch; the output wires are much longer,
  extending out far in both directions. We pay for connector wires
  between grid and outside endpoints, and for the protocol's auxiliary
  triangles. Per output copy, the connectors save twice the triangle
  cost and the auxiliaries cost once the triangle cost, up to errors.
  Hence the output wire price allows paying for everything including
  the tile (up to an arbitrarily small error).
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor
namespace Robust.Label

open _root_.OAI.NumberTheory.Transcendence.Tensor.Robust.Grid

/-! ## Lattice geometry -/

variable (t : Label) {R : ℕ}

variable (o : Plane)

/-! ## Pricing the protocol -/

def inLayout (R : ℕ) (o : Plane) : Layout Plane (Input R t.A) :=
  Layout.pi fun c => t.layout.map (t.place o c)

def downLayout (d : Down R) : Layout Plane (Tri t.A) :=
  Layout.triple (t.downSite o d .a) (t.downSite o d .b) (t.downSite o d .c) t.A

def auxLayout (R : ℕ) (o : Plane) : Layout Plane (Aux R t.A) :=
  (Layout.pi (t.downLayout o)).prod
    (Layout.pi fun p => Layout.pi fun i => Layout.atom (t.track o p i) t.A)

def protocol (R : ℕ) (o : Plane) (f : Side → Plane) : Layout Plane (Board t R) :=
  ((t.inLayout R o).prod (t.outLayout R f)).prod (t.auxLayout R o)

/-! ## The wire length estimate -/

/-! ## Finishing -/

open Filter

end Robust.Label

open Robust

end OAI.NumberTheory.Transcendence.Tensor
end
end
end

section
-- module Solutions.OAIQ840LP.Transcendence_Tensor_Sensor_GateAPI
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.isAlgebraic_algebraicClosure_rat _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Gate utilities and core multiplicity interface

Including:

* A restriction of a fixed gate can always be effected also by sparse matrices
  (as a function of only the **output** gate format size). In particular one can
  witness failure of polynomial identities on the orbit by sparse short
  parameters, independent of input size.
* Restriction preserves cell decompositions and low-rank corrections.
* Size estimates don't use catalyst budget in `Valid`.
* `Core` interface: a small integer high-multiplicity separator against the
  ideal gate for seams (including rank corrections). Used to build the
  arithmetic sensor.
-/
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Sensor

open MatrixApprox
variable {p q r : Ports} {K L : Type} {s : Target}

/-! ## Restricting gates -/

/-! ## Cell realizations as data -/

variable {u : CellShape}

namespace Target
/-! ## Sizing -/

/-- Variant of `Valid` omitting the catalyst budget. -/
structure Admissible (t : Target) : Prop where
  idle : Nonempty t.I
  read : Nonempty t.X
  swap : Nonempty t.Y
  inj_left (w) : Function.Injective (fun x => t.add x w)
  inj_right (x) : Function.Injective (t.add x)
  expansion : t.bitZ ≤ t.bitX + t.C
  slope_pos : 0 < t.γ
  slope : t.γ ≤ 1/10
  cells : 0 ≤ t.ν
  slants : 0 ≤ t.τ
  slack : 10 ≤ t.C
  gap : 1000 * t.C ≤ t.γ * (t.bitX + 2 * t.bitY - t.ν - 2 * t.τ)
  slack_le : t.C ≤ t.R
  excess : t.γ * t.M ≤ t.R
  excess_le : t.R ≤ t.L
  state : t.N ≤ t.L

end Target

end OAI.NumberTheory.Transcendence.Tensor.Sensor
end
end
end

section
-- module Solutions.OAIQ840LP.Transcendence_Tensor_Sensor_Lift
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.isAlgebraic_algebraicClosure_rat _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The single-gate sensor lift

We use a Laurent catalyst. This changes the construction of §S (paper 1)
and avoids a lower bound on an auxiliary product length for amortizing
a catalyst. Here the catalyst itself costs — and refunds — just one
W-to-C wire of alphabet X (up to O(1)).

Write x,w for X-labels. An added BC wire checks

    add xB wB = add xC wC.

On the ideal this forces xC = xW (using preservation of w). We want
also xW = xB; then necessarily all w match. Use catalyst wire
ends kW, kC ∈ X. Send both

    kW (from W), kC + xC (from C)

to B, where this time + is *integer* addition (enumerate X).
Check kW + xB = kC + xC. Then the sum of local exponents

    (xW² + 2*xW*kW) - 2*xC*(kC+xC) + xB²

on the ideal is (xW−xB)². Thus we can degenerate to exactly the
product of shared labels (including kW = kC), and compare prices by
the Laurent multiplicity theorem. Importantly, the degeneration
is priced on arbitrary raw tensors where the exponents need not be
nonnegative.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Sensor.Target

open MatrixApprox _root_.OAI.NumberTheory.Transcendence.Tensor.Dual Classical

variable (t : Target)

/-! ## Lifted layout -/

def full : Layout Plane t.Full :=
  (Layout.wire siteA siteC _).prod <|
  (Layout.triple siteA siteC t.siteB _).prod <|
  (Layout.wire siteA t.siteB _).prod <|
  (Layout.triple t.siteW siteC t.siteB _).prod <|
  (Layout.wire t.siteW siteC _).prod <|
  Layout.wire t.siteW siteC _

open Full

/-! ## Lift with Laurent weights -/

/-! ## Pricing the lift -/

end OAI.NumberTheory.Transcendence.Tensor.Sensor.Target
end
end
end

section
-- module Solutions.OAIQ840LP.Transcendence_Tensor_Sensor_Principle
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.isAlgebraic_algebraicClosure_rat _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Sensor principle assembly interface

We derive the sensor from a separated, single-target core obligation. This way the
price/multiplicity argument does not need to know anything about the place transfer
argument; the interface is only the existence of an integral functional satisfying
some identities.
-/

section
namespace OAI.NumberTheory.Transcendence.Tensor.Sensor

/-- Core multiplicity obstruction (on the target's compact port sizes only). -/
class SensorCore : Prop where
  core (s : Target) : s.Admissible → Core s

/-- Sensor, also without the catalyst bound. -/
class SensorStrong : Prop where
  defender (s : Target) : s.Admissible → Nonempty (Defender s)

end OAI.NumberTheory.Transcendence.Tensor.Sensor
end
end


