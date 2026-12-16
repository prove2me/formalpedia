-- Prove2me | Definitions.hex_fc.hex_a7.Def_OAIQ844VE390
-- name    : OAIQ844VE390
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T21:42:01.65215+00:00
-- url     : https://prove2.me/theorems/fca7de87-46f7-5b55-8e78-1c2fa8e77f51
-- title:
--   Definitions bundle OAIQ844VE390 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 452 declarations of OpenAI's Lean: 334 definitions and 118 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels.ec98438_1632_1_100`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels.ec98438_1632_1_101`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels.ec98438_1632_1_102`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels.ec98438_1632_1_103`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels.ec98438_1632_1_104`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels.ec98438_1632_1_105`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels.ec98438_1632_1_113`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels.ec98438_1632_1_114`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels.ec98438_1632_1_116`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels.ec98438_1632_1_117`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels.ec98438_1632_1_12`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels.ec98438_1632_1_120`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels.ec98438_1632_1_125`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels.ec98438_1632_1_126`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels.ec98438_1632_1_127`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels.ec98438_1632_1_128`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels.ec98438_1632_1_129`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels.ec98438_1632_1_130`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels.ec98438_1632_1_131`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels.ec98438_1632_1_132`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels.ec98438_1632_1_133`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels.ec98438_1632_1_134`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels.ec98438_1632_1_135`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels.ec98438_1632_1_136`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels.ec98438_1632_1_137`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels.ec98438_1632_1_138`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels.ec98438_1632_1_139`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels.ec98438_1632_1_140`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels.ec98438_1632_1_141`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels.ec98438_1632_1_142`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels.ec98438_1632_1_143`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels.ec98438_1632_1_144`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels.ec98438_1632_1_146`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels.ec98438_1632_1_149`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels.ec98438_1632_1_150`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels.ec98438_1632_1_151`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels.ec98438_1632_1_152`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels.ec98438_1632_1_155`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels.ec98438_1632_1_156`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels.ec98438_1632_1_157` and 294 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Obstruction_ProbeCongruences`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/ProbeCongruences.lean), [`EffectiveVojta_Obstruction_TransportParameters`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/TransportParameters.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE373`, `OAIQ844VE378`, `OAIQ844VE379` and `OAIQ844VE380` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE397`, `OAIQ844VE398` and `OAIQ844VE412`.
-- source:
--   OpenAI, Vojta's conjecture and strong Bombieri-Lang, OpenAI Math Release, December 11, 2026, https://github.com/openai/math (result family 383; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/NumberTheory at commit 0a7d702

import Lean
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Algebra.Group.Pointwise.Set.ListOfFn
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
import Mathlib.Algebra.Polynomial.Taylor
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
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.Analysis.Normed.Field.WithAbs
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.Int.ModEq
import Mathlib.Data.List.Nodup
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Kronecker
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
import Mathlib.NumberTheory.Chebyshev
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
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RamificationInertia.Ramification
import Mathlib.RingTheory.Valuation.Integral
import Mathlib.RingTheory.WittVector.Teichmuller
import Mathlib.RingTheory.WittVector.Truncated
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_9f.hex_e0.Def_OAIQ844VE373
import Definitions.hex_28.hex_26.Def_OAIQ844VE378
import Definitions.hex_d3.hex_cb.Def_OAIQ844VE379
import Definitions.hex_a2.hex_89.Def_OAIQ844VE380

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_ProbeCongruences
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatN_1 _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instLattice _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Loom.instFiniteConfig _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Soup.instFiniteConfig _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Simulating the target probes

At each helper we transform both probe matrices by the same change of columns.
Modulo the prescribed prime power, this translates and truncates the Taylor
expansions to agree with those at the target.
-/

namespace OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels

open Real (exp log)
open MvPolynomial OAI.NumberTheory.Vojta.Geometry.Jacobian.JetObstruction

variable {g : JetAgreement} (v : g.Labels) (T : ℕ)

@[reducible] noncomputable def ec98438_982_1_52 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6553480003276788) ec98438_982_1_44

@[reducible] noncomputable def ec98438_982_1_56 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6553480003276788) ec98438_982_1_52

@[reducible] noncomputable def ec98438_982_1_61 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6553480003276788) ec98438_982_1_56

@[reducible] noncomputable def ec98438_982_1_63 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6553480003276788) ec98438_982_1_61

@[reducible] noncomputable def ec98438_982_1_65 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6553480003276788) ec98438_982_1_63

@[reducible] noncomputable def ec98438_982_1_69 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6553480003276788) ec98438_982_1_65

@[reducible] noncomputable def ec98438_982_1_72 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6553480003276788) ec98438_982_1_69

@[reducible] noncomputable def ec98438_982_1_130 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec98438_982_1_18 ec98438_982_1_127

@[reducible] noncomputable def ec98438_982_1_160 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6553480003276788) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6553480003276788) ec98438_982_1_35) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6553480003276788) ec98438_982_1_35 (ec98438_982_1_128 g) (ec98438_982_1_124 g)

@[reducible] noncomputable def ec98438_982_1_164 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6553480003276788) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6553480003276788) ec98438_982_1_44) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6553480003276788) ec98438_982_1_44 ec98438_982_1_101 (ec98438_982_1_160 g)

@[reducible] noncomputable def ec98438_982_1_166 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6553480003276788) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6553480003276788) ec98438_982_1_52) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6553480003276788) ec98438_982_1_52 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) (ec98438_982_1_164 g)

@[reducible] noncomputable def ec98438_982_1_168 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6553480003276788) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6553480003276788) ec98438_982_1_56) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6553480003276788) ec98438_982_1_56 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g) (ec98438_982_1_166 g)

@[reducible] noncomputable def ec98438_982_1_172 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6553480003276788) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6553480003276788) ec98438_982_1_61) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6553480003276788) ec98438_982_1_61 (ec98438_982_1_98 g) (ec98438_982_1_168 g)

@[reducible] noncomputable def ec98438_982_1_174 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6553480003276788) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6553480003276788) ec98438_982_1_63) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6553480003276788) ec98438_982_1_63 (ec98438_982_1_90 g) (ec98438_982_1_172 g)

@[reducible] noncomputable def ec98438_982_1_175 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6553480003276788) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6553480003276788) ec98438_982_1_65) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6553480003276788) ec98438_982_1_65 (ec98438_982_1_114 g) (ec98438_982_1_174 g)

@[reducible] noncomputable def ec98438_982_1_176 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6553480003276788) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6553480003276788) ec98438_982_1_69) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6553480003276788) ec98438_982_1_69 (ec98438_982_1_108 g) (ec98438_982_1_175 g)

@[reducible] noncomputable def ec98438_982_1_181 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6553480003276788) ec98438_982_1_72 (ec98438_982_1_176 g)

@[reducible] noncomputable def ec98438_1632_1_9 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4360000002132) (nat_lit 1)

@[reducible] noncomputable def ec98438_1632_1_12 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (nat_lit 1)

@[reducible] noncomputable def ec98438_1632_1_18 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 560000000180400) (nat_lit 1)

@[reducible] noncomputable def ec98438_1632_1_19 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g → Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g)) → Nat :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))) ↦ @OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels.prime g v i

@[reducible] noncomputable def ec98438_1632_1_23 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g)

@[reducible] noncomputable def ec98438_1632_1_26 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (T : Nat) → {M : Type} → [AddCommMonoid.{0} M] → Finset.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Deep g T) → (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Deep g T → M) → M :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ @Finset.sum.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Deep g T)

@[reducible] noncomputable def ec98438_1632_1_27 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 160) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g)

@[reducible] noncomputable def ec98438_1632_1_28 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Type → Type → Type :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ Matrix.{0, 0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Row g T)

@[reducible] noncomputable def ec98438_1632_1_29 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 300) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g)

@[reducible] noncomputable def ec98438_1632_1_31 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g → Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g)) → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))) ↦ @OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels.z g v i

@[reducible] noncomputable def ec98438_1632_1_33 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 560000000180400) ec98438_1632_1_18

@[reducible] noncomputable def ec98438_1632_1_34 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) ec98438_1632_1_12

@[reducible] noncomputable def ec98438_1632_1_38 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (T : Nat) → [AddCommMonoid.{0} Int] → Finset.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Deep g T) → (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Deep g T → Int) → Int :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ @ec98438_1632_1_26 g T Int

@[reducible] noncomputable def ec98438_1632_1_40 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec98438_1632_1_29 g)

@[reducible] noncomputable def ec98438_1632_1_41 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (T : Nat) → [AddCommMonoid.{0} Real] → Finset.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Deep g T) → (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Deep g T → Real) → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ @ec98438_1632_1_26 g T Real

@[reducible] noncomputable def ec98438_1632_1_42 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g → Nat → Nat :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) ↦ OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prec (@OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels.params g v) T

@[reducible] noncomputable def ec98438_1632_1_43 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4360000002132) ec98438_1632_1_9

@[reducible] noncomputable def ec98438_1632_1_48 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g → Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g)) → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))) ↦ ec98438_1632_1_11 (ec98438_1632_1_19 g v i)

@[reducible] noncomputable def ec98438_1632_1_49 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) ec98438_1632_1_34

@[reducible] noncomputable def ec98438_1632_1_50 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 560000000180400) ec98438_1632_1_33

@[reducible] noncomputable def ec98438_1632_1_55 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4360000002132) ec98438_1632_1_43

@[reducible] noncomputable def ec98438_1632_1_56 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) ↦ ec98438_1632_1_11 (ec98438_1632_1_42 g v T)

@[reducible] noncomputable def ec98438_1632_1_58 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g → Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g)) → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))) ↦ Real.log (ec98438_1632_1_48 g v i)

@[reducible] noncomputable def ec98438_1632_1_60 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g → (T : Nat) → Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g)) → Bool → Matrix.{0, 0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Row g T) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Deep g T) Int :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))) (a : Bool) ↦ OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.full g T (ec98438_1632_1_31 g v i) a

@[reducible] noncomputable def ec98438_1632_1_61 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g → (T : Nat) → Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g)) → Bool → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Row g T → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Deep g T → Int :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))) (a : Bool) (b : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Row g T) ↦ ec98438_1632_1_60 g v T i a b

@[reducible] noncomputable def ec98438_1632_1_62 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g → Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g)) → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))) ↦ Real.exp (ec98438_1632_1_58 g v i)

@[reducible] noncomputable def ec98438_1632_1_63 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4360000002132) ec98438_1632_1_55

@[reducible] noncomputable def ec98438_1632_1_64 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 560000000180400) ec98438_1632_1_50

@[reducible] noncomputable def ec98438_1632_1_67 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) ec98438_1632_1_49

@[reducible] noncomputable def ec98438_1632_1_68 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g → Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g)) → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec98438_1632_1_48 g v i)

@[reducible] noncomputable def ec98438_1632_1_69 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec98438_1632_1_67

@[reducible] noncomputable def ec98438_1632_1_70 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec98438_1632_1_67

@[reducible] noncomputable def ec98438_1632_1_71 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec98438_1632_1_56 g v T)

@[reducible] noncomputable def ec98438_1632_1_72 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4360000002132) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4360000002132) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4360000002132) (nat_lit 1) ec98438_1632_1_46 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4360000002132))

@[reducible] noncomputable def ec98438_1632_1_73 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 560000000180400) ec98438_1632_1_64

@[reducible] noncomputable def ec98438_1632_1_74 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4360000002132) ec98438_1632_1_63

@[reducible] noncomputable def ec98438_1632_1_75 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g → Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g)) → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec98438_1632_1_68 g v i)

@[reducible] noncomputable def ec98438_1632_1_76 :
    Nat :=
  ec98438_1632_1_70 (nat_lit 1)

@[reducible] noncomputable def ec98438_1632_1_77 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 560000000180400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 560000000180400) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 560000000180400) (nat_lit 1) ec98438_1632_1_46 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 560000000180400))

@[reducible] noncomputable def ec98438_1632_1_79 :
    Nat :=
  ec98438_1632_1_69 (nat_lit 1)

@[reducible] noncomputable def ec98438_1632_1_82 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (T : Nat) → Fintype.{0} (OAI.NumberTheory.Transcendence.PolyAction.Mon.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.depth g T)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ @OAI.NumberTheory.Transcendence.PolyAction.Mon.instFintypeOfFinite.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.depth g T) (@Finite.of_fintype.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.fin g))

@[reducible] noncomputable def ec98438_1632_1_85 :
    Nat :=
  ec98438_1632_1_70 ec98438_1632_1_12

@[reducible] noncomputable def ec98438_1632_1_86 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4360000002132) ec98438_1632_1_74

@[reducible] noncomputable def ec98438_1632_1_87 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 560000000180400) ec98438_1632_1_73

@[reducible] noncomputable def ec98438_1632_1_89 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g → Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g)) → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))) ↦ @Nat.cast.{0} Real (@AddMonoidWithOne.toNatCast.{0} Real ec98438_1632_1_39) (ec98438_1632_1_19 g v i)

@[reducible] noncomputable def ec98438_1632_1_90 :
    Nat :=
  Nat.mul (nat_lit 2) ec98438_1632_1_79

@[reducible] noncomputable def ec98438_1632_1_92 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (T : Nat) → Finset.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Deep g T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ @Finset.univ.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Deep g T) (ec98438_1632_1_82 g T)

@[reducible] noncomputable def ec98438_1632_1_93 :
    Nat :=
  ec98438_1632_1_69 ec98438_1632_1_34

@[reducible] noncomputable def ec98438_1632_1_94 :
    Nat :=
  ec98438_1632_1_70 ec98438_1632_1_34

@[reducible] noncomputable def ec98438_1632_1_95 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g → Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g)) → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))) ↦ ec98438_1632_1_81 (ec98438_1632_1_19 g v i)

@[reducible] noncomputable def ec98438_1632_1_96 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g → Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g)) → Int :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))) ↦ ec98438_1632_1_78 (ec98438_1632_1_19 g v i)

@[reducible] noncomputable def ec98438_1632_1_97 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4360000002132) ec98438_1632_1_86

@[reducible] noncomputable def ec98438_1632_1_98 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 560000000180400) ec98438_1632_1_87

@[reducible] noncomputable def ec98438_1632_1_100 :
    Nat :=
  ec98438_1632_1_70 ec98438_1632_1_49

@[reducible] noncomputable def ec98438_1632_1_101 :
    Nat :=
  ec98438_1632_1_69 ec98438_1632_1_49

@[reducible] noncomputable def ec98438_1632_1_102 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 560000000180400) ec98438_1632_1_98

@[reducible] noncomputable def ec98438_1632_1_103 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4360000002132) ec98438_1632_1_97

@[reducible] noncomputable def ec98438_1632_1_104 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4360000002132) ec98438_1632_1_103

@[reducible] noncomputable def ec98438_1632_1_105 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 560000000180400) ec98438_1632_1_102

@[reducible] noncomputable def ec98438_1632_1_113 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (T : Nat) → (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Deep g T → Real) → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ @ec98438_1632_1_41 g T Real.instAddCommMonoid (ec98438_1632_1_92 g T)

@[reducible] noncomputable def ec98438_1632_1_114 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g → Nat → Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g)) → Nat :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))) ↦ @HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (ec98438_1632_1_19 g v i) (ec98438_1632_1_42 g v T)

@[reducible] noncomputable def ec98438_1632_1_116 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4360000002132) ec98438_1632_1_104

@[reducible] noncomputable def ec98438_1632_1_117 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 560000000180400) ec98438_1632_1_105

@[reducible] noncomputable def ec98438_1632_1_120 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g → Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g)) → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))) ↦ ec98438_1632_1_54 (ec98438_1632_1_96 g v i)

@[reducible] noncomputable def ec98438_1632_1_125 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 560000000180400) ec98438_1632_1_117

@[reducible] noncomputable def ec98438_1632_1_126 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g → Nat → Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g)) → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))) ↦ ec98438_1632_1_52 (ec98438_1632_1_56 g v T) (ec98438_1632_1_58 g v i)

@[reducible] noncomputable def ec98438_1632_1_127 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4360000002132) ec98438_1632_1_116

@[reducible] noncomputable def ec98438_1632_1_128 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g → (T : Nat) → Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g)) → Matrix.{0, 0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Deep g T) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Col g T) Int → Bool → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Row g T → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Col g T → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Deep g T → Int :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))) (M : Matrix.{0, 0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Deep g T) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Col g T) Int) (a : Bool) (b : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Row g T) (c : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Col g T) (j : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Deep g T) ↦ @ec98438_1632_1_30 (@instHMul.{0} Int Int.instMul) (ec98438_1632_1_61 g v T i a b j) (M j c)

@[reducible] noncomputable def ec98438_1632_1_129 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g → Nat → Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g)) → Int :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))) ↦ ec98438_1632_1_10 (ec98438_1632_1_114 g v T i)

@[reducible] noncomputable def ec98438_1632_1_130 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g → (T : Nat) → Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g)) → Bool → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Row g T → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Deep g T → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))) (a : Bool) (b : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Row g T) (i_1 : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Deep g T) ↦ ec98438_1632_1_80 (ec98438_1632_1_61 g v T i a b i_1)

@[reducible] noncomputable def ec98438_1632_1_131 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g → Nat → Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g)) → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))) ↦ ec98438_1632_1_83 (ec98438_1632_1_48 g v i) (ec98438_1632_1_42 g v T)

@[reducible] noncomputable def ec98438_1632_1_132 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g → Nat → Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g)) → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))) ↦ Real.exp (ec98438_1632_1_126 g v T i)

@[reducible] noncomputable def ec98438_1632_1_133 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g → Nat → Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g)) → Int :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))) ↦ @ec98438_1632_1_24 (@ec98438_1632_1_6 (@NPow.toPow.{0} Int (@Monoid.toNPow.{0} Int Int.instMonoid))) (ec98438_1632_1_10 (ec98438_1632_1_19 g v i)) (ec98438_1632_1_42 g v T)

@[reducible] noncomputable def ec98438_1632_1_134 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g → Nat → Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g)) → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec98438_1632_1_126 g v T i)

@[reducible] noncomputable def ec98438_1632_1_135 :
    Nat :=
  Nat.add ec98438_1632_1_76 ec98438_1632_1_85

@[reducible] noncomputable def ec98438_1632_1_136 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 560000000180400) ec98438_1632_1_125

@[reducible] noncomputable def ec98438_1632_1_137 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4360000002132) ec98438_1632_1_127

@[reducible] noncomputable def ec98438_1632_1_138 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g → Nat → Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g)) → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))) ↦ ec98438_1632_1_83 (ec98438_1632_1_62 g v i) (ec98438_1632_1_42 g v T)

@[reducible] noncomputable def ec98438_1632_1_139 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g → Nat → Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g)) → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))) ↦ ec98438_1632_1_17 (ec98438_1632_1_129 g v T i)

@[reducible] noncomputable def ec98438_1632_1_140 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 560000000180400) ec98438_1632_1_136

@[reducible] noncomputable def ec98438_1632_1_141 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4360000002132) ec98438_1632_1_137

@[reducible] noncomputable def ec98438_1632_1_142 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4360000002132) ec98438_1632_1_141

@[reducible] noncomputable def ec98438_1632_1_143 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g → Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g)) → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))) ↦ ec98438_1632_1_99 (ec98438_1632_1_89 g v i)

@[reducible] noncomputable def ec98438_1632_1_144 :
    Nat :=
  Nat.add ec98438_1632_1_90 ec98438_1632_1_94

@[reducible] noncomputable def ec98438_1632_1_146 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 560000000180400) ec98438_1632_1_140

@[reducible] noncomputable def ec98438_1632_1_149 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4360000002132) ec98438_1632_1_142

@[reducible] noncomputable def ec98438_1632_1_150 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (T : Nat) → (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Deep g T → Real) → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ @ec98438_1632_1_41 g T (@NonUnitalNonAssocSemiring.toAddCommMonoid.{0} Real ec98438_1632_1_66) (ec98438_1632_1_92 g T)

@[reducible] noncomputable def ec98438_1632_1_151 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec98438_1632_1_52 ec98438_1632_1_121 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g)

@[reducible] noncomputable def ec98438_1632_1_152 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec98438_1632_1_52 ec98438_1632_1_122 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g)

@[reducible] noncomputable def ec98438_1632_1_155 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec98438_1632_1_52 ec98438_1632_1_118 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g)

@[reducible] noncomputable def ec98438_1632_1_156 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec98438_1632_1_52 ec98438_1632_1_119 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g)

@[reducible] noncomputable def ec98438_1632_1_157 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ Real.exp (ec98438_1632_1_151 g)

@[reducible] noncomputable def ec98438_1632_1_158 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ Real.exp (ec98438_1632_1_156 g)

@[reducible] noncomputable def ec98438_1632_1_159 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ Real.exp (ec98438_1632_1_152 g)

theorem ec98438_1632_1_160 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (Real.exp (ec98438_1632_1_156 g))) (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec98438_1632_1_156 g))) (ec98438_1632_1_156 g)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec98438_1632_1_156 g)

@[reducible] noncomputable def ec98438_1632_1_161 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g → Nat → Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g)) → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))) ↦ ec98438_1632_1_81 (ec98438_1632_1_114 g v T i)

@[reducible] noncomputable def ec98438_1632_1_162 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g → Nat → Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g)) → Int :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))) ↦ ec98438_1632_1_78 (ec98438_1632_1_114 g v T i)

theorem ec98438_1632_1_163 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (Real.exp (ec98438_1632_1_155 g))) (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec98438_1632_1_155 g))) (ec98438_1632_1_155 g)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec98438_1632_1_155 g)

@[reducible] noncomputable def ec98438_1632_1_164 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ Real.exp (ec98438_1632_1_155 g)

theorem ec98438_1632_1_165 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (Real.exp (ec98438_1632_1_152 g))) (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec98438_1632_1_152 g))) (ec98438_1632_1_152 g)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec98438_1632_1_152 g)

theorem ec98438_1632_1_166 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (Real.exp (ec98438_1632_1_151 g))) (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec98438_1632_1_151 g))) (ec98438_1632_1_151 g)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec98438_1632_1_151 g)

theorem ec98438_1632_1_167 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec98438_1632_1_156 g))) (ec98438_1632_1_156 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ (ec98438_1632_1_160 g).2

@[reducible] noncomputable def ec98438_1632_1_168 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4360000002132) ec98438_1632_1_149

@[reducible] noncomputable def ec98438_1632_1_172 :
    Nat :=
  Nat.add ec98438_1632_1_93 ec98438_1632_1_100

@[reducible] noncomputable def ec98438_1632_1_175 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec98438_1632_1_158 g)

@[reducible] noncomputable def ec98438_1632_1_176 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec98438_1632_1_157 g)

@[reducible] noncomputable def ec98438_1632_1_177 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec98438_1632_1_164 g)

@[reducible] noncomputable def ec98438_1632_1_178 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g → Nat → Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g)) → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))) ↦ ec98438_1632_1_143 g v i (ec98438_1632_1_42 g v T)

@[reducible] noncomputable def ec98438_1632_1_179 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g → Nat → Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g)) → Int :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))) ↦ @ec98438_1632_1_24 (@ec98438_1632_1_6 (@NPow.toPow.{0} Int (@Monoid.toNPow.{0} Int (@Semiring.toMonoid.{0} Int Int.instSemiring)))) (ec98438_1632_1_96 g v i) (ec98438_1632_1_42 g v T)

@[reducible] noncomputable def ec98438_1632_1_180 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec98438_1632_1_159 g)

@[reducible] noncomputable def ec98438_1632_1_181 :
    Nat → Nat :=
  Nat.add ec98438_1632_1_172

@[reducible] noncomputable def ec98438_1632_1_184 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4360000002132) ec98438_1632_1_168

theorem ec98438_1632_1_185 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec98438_1632_1_164 g) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec98438_1632_1_164 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec98438_1632_1_164 g) → @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec98438_1632_1_164 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec98438_1632_1_164 g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec98438_1632_1_164 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec98438_1632_1_164 g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec98438_1632_1_164 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec98438_1632_1_164 g) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec98438_1632_1_164 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec98438_1632_1_164 g) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec98438_1632_1_164 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec98438_1632_1_164 g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec98438_1632_1_164 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec98438_1632_1_164 g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec98438_1632_1_164 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec98438_1632_1_164 g) → @LE.le.{0} Real Real.instLE (ec98438_1632_1_164 g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec98438_1632_1_164 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec98438_1632_1_164 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec98438_1632_1_164 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec98438_1632_1_164 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec98438_1632_1_164 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g)))) (@LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec98438_1632_1_164 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec98438_1632_1_164 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec98438_1632_1_164 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g)))))))))))))) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec98438_1632_1_164 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g)

@[reducible] noncomputable def ec98438_1632_1_190 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4360000002132) ec98438_1632_1_184

@[reducible] noncomputable def ec98438_1632_1_191 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g → Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g)) → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))) ↦ ec98438_1632_1_99 (ec98438_1632_1_120 g v i)

@[reducible] noncomputable def ec98438_1632_1_192 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec98438_1632_1_190

theorem ec98438_1632_1_193 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec98438_1632_1_158 g) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec98438_1632_1_25 T) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec98438_1632_1_158 g) (ec98438_1632_1_25 T))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec98438_1632_1_158 g) → @LT.lt.{0} Real Real.instLT (ec98438_1632_1_25 T) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec98438_1632_1_158 g) (ec98438_1632_1_25 T)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec98438_1632_1_158 g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec98438_1632_1_25 T) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec98438_1632_1_158 g) (ec98438_1632_1_25 T)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec98438_1632_1_158 g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (ec98438_1632_1_25 T) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec98438_1632_1_158 g) (ec98438_1632_1_25 T))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec98438_1632_1_158 g) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec98438_1632_1_25 T) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec98438_1632_1_158 g) (ec98438_1632_1_25 T))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec98438_1632_1_158 g) → @LE.le.{0} Real Real.instLE (ec98438_1632_1_25 T) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec98438_1632_1_158 g) (ec98438_1632_1_25 T)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec98438_1632_1_158 g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec98438_1632_1_25 T) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec98438_1632_1_158 g) (ec98438_1632_1_25 T)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec98438_1632_1_158 g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (ec98438_1632_1_25 T) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec98438_1632_1_158 g) (ec98438_1632_1_25 T))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec98438_1632_1_158 g) → @LE.le.{0} Real Real.instLE (ec98438_1632_1_158 g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec98438_1632_1_158 g) (ec98438_1632_1_25 T)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec98438_1632_1_25 T) → @LE.le.{0} Real Real.instLE (ec98438_1632_1_25 T) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec98438_1632_1_158 g) (ec98438_1632_1_25 T)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec98438_1632_1_158 g) (ec98438_1632_1_25 T)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec98438_1632_1_158 g) (ec98438_1632_1_25 T))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec98438_1632_1_158 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec98438_1632_1_25 T)))) (@LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec98438_1632_1_158 g) (ec98438_1632_1_25 T)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec98438_1632_1_158 g) (ec98438_1632_1_25 T))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec98438_1632_1_158 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec98438_1632_1_25 T)))))))))))))) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec98438_1632_1_158 g) (ec98438_1632_1_25 T)

@[reducible] noncomputable def ec98438_1632_1_194 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec98438_1632_1_190

theorem ec98438_1632_1_196 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec98438_1632_1_159 g) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec98438_1632_1_25 T) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec98438_1632_1_159 g) (ec98438_1632_1_25 T))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec98438_1632_1_159 g) → @LT.lt.{0} Real Real.instLT (ec98438_1632_1_25 T) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec98438_1632_1_159 g) (ec98438_1632_1_25 T)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec98438_1632_1_159 g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec98438_1632_1_25 T) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec98438_1632_1_159 g) (ec98438_1632_1_25 T)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec98438_1632_1_159 g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (ec98438_1632_1_25 T) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec98438_1632_1_159 g) (ec98438_1632_1_25 T))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec98438_1632_1_159 g) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec98438_1632_1_25 T) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec98438_1632_1_159 g) (ec98438_1632_1_25 T))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec98438_1632_1_159 g) → @LE.le.{0} Real Real.instLE (ec98438_1632_1_25 T) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec98438_1632_1_159 g) (ec98438_1632_1_25 T)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec98438_1632_1_159 g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec98438_1632_1_25 T) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec98438_1632_1_159 g) (ec98438_1632_1_25 T)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec98438_1632_1_159 g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (ec98438_1632_1_25 T) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec98438_1632_1_159 g) (ec98438_1632_1_25 T))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec98438_1632_1_159 g) → @LE.le.{0} Real Real.instLE (ec98438_1632_1_159 g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec98438_1632_1_159 g) (ec98438_1632_1_25 T)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec98438_1632_1_25 T) → @LE.le.{0} Real Real.instLE (ec98438_1632_1_25 T) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec98438_1632_1_159 g) (ec98438_1632_1_25 T)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec98438_1632_1_159 g) (ec98438_1632_1_25 T)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec98438_1632_1_159 g) (ec98438_1632_1_25 T))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec98438_1632_1_159 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec98438_1632_1_25 T)))) (@LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec98438_1632_1_159 g) (ec98438_1632_1_25 T)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec98438_1632_1_159 g) (ec98438_1632_1_25 T))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec98438_1632_1_159 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec98438_1632_1_25 T)))))))))))))) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec98438_1632_1_159 g) (ec98438_1632_1_25 T)

@[reducible] noncomputable def ec98438_1632_1_198 :
    Nat :=
  ec98438_1632_1_194 (nat_lit 1)

@[reducible] noncomputable def ec98438_1632_1_201 :
    Nat :=
  ec98438_1632_1_192 (nat_lit 1)

@[reducible] noncomputable def ec98438_1632_1_204 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec98438_1632_1_175 g) (ec98438_1632_1_47 T)

@[reducible] noncomputable def ec98438_1632_1_205 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g → (T : Nat) → Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g)) → Bool → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Row g T → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))) (a : Bool) (b : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Row g T) ↦ ec98438_1632_1_113 g T fun (c : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Deep g T) ↦ ec98438_1632_1_53 (ec98438_1632_1_61 g v T i a b c)

@[reducible] noncomputable def ec98438_1632_1_206 :
    Nat :=
  ec98438_1632_1_192 ec98438_1632_1_9

@[reducible] noncomputable def ec98438_1632_1_207 :
    Nat :=
  ec98438_1632_1_194 ec98438_1632_1_9

@[reducible] noncomputable def ec98438_1632_1_208 :
    Nat :=
  Nat.add (nat_lit 0) ec98438_1632_1_198

@[reducible] noncomputable def ec98438_1632_1_209 :
    Nat :=
  Nat.mul (nat_lit 10000000000) ec98438_1632_1_201

@[reducible] noncomputable def ec98438_1632_1_210 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec98438_1632_1_52 (ec98438_1632_1_164 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g)

@[reducible] noncomputable def ec98438_1632_1_212 :
    Nat :=
  ec98438_1632_1_194 ec98438_1632_1_43

@[reducible] noncomputable def ec98438_1632_1_213 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec98438_1632_1_52 (ec98438_1632_1_159 g) (ec98438_1632_1_25 T)

@[reducible] noncomputable def ec98438_1632_1_216 :
    Nat :=
  Nat.add ec98438_1632_1_101 ec98438_1632_1_135

@[reducible] noncomputable def ec98438_1632_1_217 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec98438_1632_1_52 (ec98438_1632_1_157 g) (ec98438_1632_1_25 T)

@[reducible] noncomputable def ec98438_1632_1_218 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g → Nat → Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g)) → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))) ↦ ec98438_1632_1_191 g v i (ec98438_1632_1_42 g v T)

@[reducible] noncomputable def ec98438_1632_1_219 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec98438_1632_1_52 (ec98438_1632_1_158 g) (ec98438_1632_1_25 T)

@[reducible] noncomputable def ec98438_1632_1_220 :
    Nat :=
  ec98438_1632_1_192 ec98438_1632_1_43

@[reducible] noncomputable def ec98438_1632_1_221 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec98438_1632_1_210 g)

@[reducible] noncomputable def ec98438_1632_1_223 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g → (T : Nat) → Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g)) → Matrix.{0, 0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Deep g T) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Col g T) Int → Bool → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Row g T → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Col g T → Int :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))) (M : Matrix.{0, 0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Deep g T) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Col g T) Int) (a : Bool) (b : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Row g T) (c : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Col g T) ↦ @ec98438_1632_1_38 g T Int.instAddCommMonoid (ec98438_1632_1_92 g T) (ec98438_1632_1_128 g v T i M a b c)

@[reducible] noncomputable def ec98438_1632_1_224 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 1089999999999)) ec98438_1632_1_208

@[reducible] noncomputable def ec98438_1632_1_225 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec98438_1632_1_219 g T)

@[reducible] noncomputable def ec98438_1632_1_226 :
    Nat :=
  ec98438_1632_1_194 ec98438_1632_1_55

@[reducible] noncomputable def ec98438_1632_1_227 :
    Nat :=
  ec98438_1632_1_192 ec98438_1632_1_55

@[reducible] noncomputable def ec98438_1632_1_231 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec98438_1632_1_217 g T)

@[reducible] noncomputable def ec98438_1632_1_232 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec98438_1632_1_213 g T)

theorem ec98438_1632_1_236 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec98438_1632_1_219 g T) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec98438_1632_1_219 g T) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec98438_1632_1_219 g T) → @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec98438_1632_1_219 g T) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec98438_1632_1_219 g T) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec98438_1632_1_219 g T) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec98438_1632_1_219 g T) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec98438_1632_1_219 g T) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec98438_1632_1_219 g T) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec98438_1632_1_219 g T) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec98438_1632_1_219 g T) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec98438_1632_1_219 g T) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec98438_1632_1_219 g T) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec98438_1632_1_219 g T) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec98438_1632_1_219 g T) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec98438_1632_1_219 g T) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec98438_1632_1_219 g T) → @LE.le.{0} Real Real.instLE (ec98438_1632_1_219 g T) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec98438_1632_1_219 g T) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec98438_1632_1_219 g T) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec98438_1632_1_219 g T) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec98438_1632_1_219 g T) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec98438_1632_1_219 g T)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g)))) (@LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec98438_1632_1_219 g T) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec98438_1632_1_219 g T) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec98438_1632_1_219 g T)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g)))))))))))))) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec98438_1632_1_219 g T) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g)

@[reducible] noncomputable def ec98438_1632_1_237 :
    Nat :=
  ec98438_1632_1_192 ec98438_1632_1_63

@[reducible] noncomputable def ec98438_1632_1_238 :
    Nat :=
  ec98438_1632_1_194 ec98438_1632_1_63

@[reducible] noncomputable def ec98438_1632_1_240 :
    Nat :=
  ec98438_1632_1_192 ec98438_1632_1_74

@[reducible] noncomputable def ec98438_1632_1_241 :
    Nat :=
  ec98438_1632_1_194 ec98438_1632_1_74

@[reducible] noncomputable def ec98438_1632_1_244 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 560000000180400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 560000000180400) ec98438_1632_1_18) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 560000000180400) ec98438_1632_1_18 (ec98438_1632_1_176 g) ec98438_1632_1_77

@[reducible] noncomputable def ec98438_1632_1_245 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec98438_1632_1_225 g T) (ec98438_1632_1_23 g)

@[reducible] noncomputable def ec98438_1632_1_246 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g → (T : Nat) → Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g)) → Matrix.{0, 0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Deep g T) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Col g T) Int → Bool → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Row g T → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Col g T → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Deep g T → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))) (M : Matrix.{0, 0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Deep g T) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Col g T) Int) (a : Bool) (b : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Row g T) (c : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Col g T) (j : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Deep g T) ↦ ec98438_1632_1_80 (ec98438_1632_1_124 (ec98438_1632_1_61 g v T i a b j) (M j c))

@[reducible] noncomputable def ec98438_1632_1_248 :
    Nat :=
  ec98438_1632_1_194 ec98438_1632_1_86

@[reducible] noncomputable def ec98438_1632_1_250 :
    Nat :=
  ec98438_1632_1_192 ec98438_1632_1_86

@[reducible] noncomputable def ec98438_1632_1_251 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec98438_1632_1_52 (ec98438_1632_1_219 g T) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g)

@[reducible] noncomputable def ec98438_1632_1_252 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec98438_1632_1_52 (ec98438_1632_1_217 g T) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g)

@[reducible] noncomputable def ec98438_1632_1_253 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ Real.exp (ec98438_1632_1_252 g T)

@[reducible] noncomputable def ec98438_1632_1_254 :
    Nat :=
  ec98438_1632_1_192 ec98438_1632_1_97

@[reducible] noncomputable def ec98438_1632_1_255 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ Real.exp (ec98438_1632_1_251 g T)

@[reducible] noncomputable def ec98438_1632_1_258 :
    Nat :=
  ec98438_1632_1_194 ec98438_1632_1_97

@[reducible] noncomputable def ec98438_1632_1_259 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec98438_1632_1_251 g T)

@[reducible] noncomputable def ec98438_1632_1_260 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec98438_1632_1_252 g T)

@[reducible] noncomputable def ec98438_1632_1_261 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec98438_1632_1_251 g T)

@[reducible] noncomputable def ec98438_1632_1_262 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g → (T : Nat) → Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g)) → Bool → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Row g T → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Deep g T → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))) (a : Bool) (b : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Row g T) (j : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Deep g T) ↦ ec98438_1632_1_52 (ec98438_1632_1_80 (ec98438_1632_1_61 g v T i a b j)) (ec98438_1632_1_132 g v T i)

@[reducible] noncomputable def ec98438_1632_1_263 :
    Nat :=
  Nat.mul (nat_lit 300) ec98438_1632_1_258

@[reducible] noncomputable def ec98438_1632_1_264 :
    Nat :=
  Nat.mul (nat_lit 399) ec98438_1632_1_254

@[reducible] noncomputable def ec98438_1632_1_265 :
    Nat :=
  Nat.mul (nat_lit 10) ec98438_1632_1_254

@[reducible] noncomputable def ec98438_1632_1_267 :
    Nat :=
  ec98438_1632_1_192 ec98438_1632_1_103

@[reducible] noncomputable def ec98438_1632_1_268 :
    Nat :=
  ec98438_1632_1_194 ec98438_1632_1_103

@[reducible] noncomputable def ec98438_1632_1_270 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (nat_lit 1)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) (nat_lit 1) (ec98438_1632_1_251 g T) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20))

@[reducible] noncomputable def ec98438_1632_1_272 :
    Nat :=
  ec98438_1632_1_194 ec98438_1632_1_104

@[reducible] noncomputable def ec98438_1632_1_273 :
    Nat :=
  ec98438_1632_1_192 ec98438_1632_1_104

@[reducible] noncomputable def ec98438_1632_1_275 :
    Nat :=
  ec98438_1632_1_192 ec98438_1632_1_116

@[reducible] noncomputable def ec98438_1632_1_276 :
    Nat :=
  ec98438_1632_1_194 ec98438_1632_1_116

@[reducible] noncomputable def ec98438_1632_1_277 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g → (T : Nat) → Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g)) → Matrix.{0, 0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Deep g T) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Col g T) Int → Bool → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Row g T → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Col g T → Int :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))) (M : Matrix.{0, 0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Deep g T) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Col g T) Int) (a : Bool) (b : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Row g T) (c : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Col g T) ↦ @HMul.hMul.{0, 0, 0} (ec98438_1632_1_28 g T (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Deep g T) Int) (Matrix.{0, 0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Deep g T) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Col g T) Int) (ec98438_1632_1_28 g T (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Col g T) Int) (@Matrix.instHMulOfFintypeOfMulOfAddCommMonoid.{0, 0, 0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Row g T) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Deep g T) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Col g T) Int (ec98438_1632_1_82 g T) Int.instMul Int.instAddCommMonoid) (ec98438_1632_1_60 g v T i a) M b c

@[reducible] noncomputable def ec98438_1632_1_278 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real → Prop :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (_a : Real) ↦ ec98438_1632_1_37 _a (ec98438_1632_1_253 g T)

@[reducible] noncomputable def ec98438_1632_1_279 :
    Nat :=
  ec98438_1632_1_194 ec98438_1632_1_127

@[reducible] noncomputable def ec98438_1632_1_280 :
    Nat :=
  ec98438_1632_1_192 ec98438_1632_1_127

@[reducible] noncomputable def ec98438_1632_1_281 :
    Nat :=
  ec98438_1632_1_194 ec98438_1632_1_137

@[reducible] noncomputable def ec98438_1632_1_282 :
    Nat :=
  ec98438_1632_1_192 ec98438_1632_1_137

@[reducible] noncomputable def ec98438_1632_1_283 :
    Nat :=
  ec98438_1632_1_194 ec98438_1632_1_141

@[reducible] noncomputable def ec98438_1632_1_284 :
    Nat :=
  ec98438_1632_1_192 ec98438_1632_1_141

@[reducible] noncomputable def ec98438_1632_1_285 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g → (T : Nat) → Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g)) → Matrix.{0, 0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Deep g T) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Col g T) Int → Bool → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Row g T → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Col g T → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))) (M : Matrix.{0, 0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Deep g T) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Col g T) Int) (a : Bool) (b : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Row g T) (c : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Col g T) ↦ ec98438_1632_1_45 (ec98438_1632_1_277 g v T i M a b c)

@[reducible] noncomputable def ec98438_1632_1_286 :
    Nat :=
  ec98438_1632_1_194 ec98438_1632_1_142

@[reducible] noncomputable def ec98438_1632_1_287 :
    Nat :=
  ec98438_1632_1_192 ec98438_1632_1_142

@[reducible] noncomputable def ec98438_1632_1_288 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g → (T : Nat) → Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g)) → Matrix.{0, 0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Deep g T) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Col g T) Int → Bool → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Row g T → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Col g T → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))) (M : Matrix.{0, 0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Deep g T) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Col g T) Int) (a : Bool) (b : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Row g T) (c : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Col g T) ↦ ec98438_1632_1_21 (ec98438_1632_1_17 (ec98438_1632_1_277 g v T i M a b c))

@[reducible] noncomputable def ec98438_1632_1_289 :
    Nat :=
  ec98438_1632_1_192 ec98438_1632_1_149

@[reducible] noncomputable def ec98438_1632_1_290 :
    Nat :=
  ec98438_1632_1_194 ec98438_1632_1_149

@[reducible] noncomputable def ec98438_1632_1_291 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4360000002132) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4360000002132) ec98438_1632_1_9) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4360000002132) ec98438_1632_1_9 (ec98438_1632_1_259 g T) ec98438_1632_1_72

@[reducible] noncomputable def ec98438_1632_1_292 :
    Nat :=
  ec98438_1632_1_192 ec98438_1632_1_168

@[reducible] noncomputable def ec98438_1632_1_293 :
    Nat :=
  ec98438_1632_1_194 ec98438_1632_1_168

@[reducible] noncomputable def ec98438_1632_1_294 :
    Nat :=
  Nat.add ec98438_1632_1_216 ec98438_1632_1_144

@[reducible] noncomputable def ec98438_1632_1_296 :
    Nat :=
  ec98438_1632_1_192 ec98438_1632_1_184

@[reducible] noncomputable def ec98438_1632_1_297 :
    Nat :=
  ec98438_1632_1_194 ec98438_1632_1_184

@[reducible] noncomputable def ec98438_1632_1_300 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g → (T : Nat) → Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g)) → Bool → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Row g T → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))) (a : Bool) (b : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Row g T) ↦ ec98438_1632_1_113 g T (ec98438_1632_1_262 g v T i a b)

@[reducible] noncomputable def ec98438_1632_1_302 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec98438_1632_1_259 g T) ec98438_1632_1_123

@[reducible] noncomputable def ec98438_1632_1_306 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g → Nat → Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g)) → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))) ↦ @HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) (ec98438_1632_1_251 g T) (ec98438_1632_1_126 g v T i)

@[reducible] noncomputable def ec98438_1632_1_307 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g → Nat → Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g)) → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))) ↦ Real.exp (ec98438_1632_1_306 g v T i)

@[reducible] noncomputable def ec98438_1632_1_308 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g → Nat → Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g)) → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))) ↦ ec98438_1632_1_52 (ec98438_1632_1_255 g T) (ec98438_1632_1_132 g v T i)

@[reducible] noncomputable def ec98438_1632_1_311 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g → Nat → Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) ec98438_1632_1_12) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) ec98438_1632_1_12 (ec98438_1632_1_126 g v T i) (ec98438_1632_1_270 g T)

@[reducible] noncomputable def ec98438_1632_1_312 :
    Nat :=
  Nat.add ec98438_1632_1_206 ec98438_1632_1_226

theorem ec98438_1632_1_314 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (nat_lit 0) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (ec98438_1632_1_156 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 300) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g))) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec98438_1632_1_156 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g) Bool.true (nat_lit 300) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec98438_1632_1_119 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g) Bool.true (nat_lit 300) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.negate ec98438_1632_1_110 Bool.false (nat_lit 300) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 300))))

@[reducible] noncomputable def ec98438_1632_1_317 :
    Nat :=
  Nat.add ec98438_1632_1_209 ec98438_1632_1_248

@[reducible] noncomputable def ec98438_1632_1_320 :
    Nat :=
  ec98438_1632_1_0 ec98438_1632_1_317

@[reducible] noncomputable def ec98438_1632_1_321 :
    Nat :=
  Nat.add ec98438_1632_1_238 ec98438_1632_1_241

@[reducible] noncomputable def ec98438_1632_1_323 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g → (T : Nat) → Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g)) → Bool → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Row g T → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))) (a : Bool) (b : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Row g T) ↦ ec98438_1632_1_150 g T fun (i_1 : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Deep g T) ↦ ec98438_1632_1_106 (ec98438_1632_1_80 (ec98438_1632_1_61 g v T i a b i_1)) (ec98438_1632_1_132 g v T i)

@[reducible] noncomputable def ec98438_1632_1_325 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g → (T : Nat) → Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g)) → Bool → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Row g T → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))) (a : Bool) (b : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Row g T) ↦ ec98438_1632_1_106 (ec98438_1632_1_150 g T (ec98438_1632_1_130 g v T i a b)) (ec98438_1632_1_132 g v T i)

@[reducible] noncomputable def ec98438_1632_1_328 :
    Nat :=
  Nat.add ec98438_1632_1_250 ec98438_1632_1_258

@[reducible] noncomputable def ec98438_1632_1_329 :
    Nat :=
  Nat.add ec98438_1632_1_237 ec98438_1632_1_276

@[reducible] noncomputable def ec98438_1632_1_330 :
    Nat :=
  ec98438_1632_1_0 ec98438_1632_1_328

@[reducible] noncomputable def ec98438_1632_1_332 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 560000000180400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 560000000180400) ec98438_1632_1_33) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 560000000180400) ec98438_1632_1_33 (ec98438_1632_1_259 g T) (ec98438_1632_1_244 g)

@[reducible] noncomputable def ec98438_1632_1_333 :
    Nat :=
  Nat.add ec98438_1632_1_273 ec98438_1632_1_268

@[reducible] noncomputable def ec98438_1632_1_334 :
    Nat :=
  Nat.add ec98438_1632_1_263 ec98438_1632_1_272

@[reducible] noncomputable def ec98438_1632_1_335 :
    Nat :=
  Nat.add ec98438_1632_1_220 ec98438_1632_1_289

@[reducible] noncomputable def ec98438_1632_1_336 :
    Nat :=
  Nat.add ec98438_1632_1_240 ec98438_1632_1_283

@[reducible] noncomputable def ec98438_1632_1_337 :
    Nat :=
  Nat.add ec98438_1632_1_267 ec98438_1632_1_282

@[reducible] noncomputable def ec98438_1632_1_338 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4360000002132) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4360000002132) ec98438_1632_1_43) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4360000002132) ec98438_1632_1_43 (ec98438_1632_1_225 g T) (ec98438_1632_1_291 g T)

@[reducible] noncomputable def ec98438_1632_1_340 :
    Nat :=
  Nat.add ec98438_1632_1_279 ec98438_1632_1_281

theorem ec98438_1632_1_341 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec98438_1632_1_158 g) (ec98438_1632_1_25 T)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) ↦ (ec98438_1632_1_193 g T).1 (ec98438_1632_1_160 g).1 (ec98438_1632_1_269 T hT)

@[reducible] noncomputable def ec98438_1632_1_343 :
    Nat :=
  Nat.add ec98438_1632_1_292 ec98438_1632_1_265

@[reducible] noncomputable def ec98438_1632_1_344 :
    Nat :=
  Nat.add ec98438_1632_1_296 ec98438_1632_1_264

@[reducible] noncomputable def ec98438_1632_1_347 :
    Nat :=
  Nat.add ec98438_1632_1_280 ec98438_1632_1_293

@[reducible] noncomputable def ec98438_1632_1_348 :
    Nat :=
  Nat.add ec98438_1632_1_286 ec98438_1632_1_290

@[reducible] noncomputable def ec98438_1632_1_350 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 560000000180400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 560000000180400) ec98438_1632_1_50) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 560000000180400) ec98438_1632_1_50 ec98438_1632_1_112 (ec98438_1632_1_332 g T)

@[reducible] noncomputable def ec98438_1632_1_351 :
    Nat :=
  Nat.add ec98438_1632_1_287 ec98438_1632_1_297

@[reducible] noncomputable def ec98438_1632_1_354 :
    Nat :=
  Nat.add ec98438_1632_1_227 ec98438_1632_1_321

@[reducible] noncomputable def ec98438_1632_1_355 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g → Nat → Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) ec98438_1632_1_34) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) ec98438_1632_1_34 (ec98438_1632_1_252 g T) (ec98438_1632_1_311 g v T i)

@[reducible] noncomputable def ec98438_1632_1_357 :
    Nat :=
  Nat.add ec98438_1632_1_330 ec98438_1632_1_224

@[reducible] noncomputable def ec98438_1632_1_358 :
    Nat :=
  Nat.add ec98438_1632_1_335 ec98438_1632_1_207

@[reducible] noncomputable def ec98438_1632_1_359 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g → Nat → Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4360000002132) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4360000002132) ec98438_1632_1_55) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4360000002132) ec98438_1632_1_55 (ec98438_1632_1_134 g v T i) (ec98438_1632_1_338 g T)

@[reducible] noncomputable def ec98438_1632_1_360 :
    Nat :=
  Nat.add ec98438_1632_1_337 ec98438_1632_1_212

theorem ec98438_1632_1_363 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec98438_1632_1_158 g) (ec98438_1632_1_25 T))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec98438_1632_1_158 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec98438_1632_1_25 T))) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) ↦ (ec98438_1632_1_193 g T).2.2.2.2.2.2.2.2.2.2.1 (ec98438_1632_1_341 g T hT)

theorem ec98438_1632_1_365 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec98438_1632_1_219 g T) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) ↦ (ec98438_1632_1_236 g T).1 (ec98438_1632_1_341 g T hT) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height_pos g)

@[reducible] noncomputable def ec98438_1632_1_367 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g → Nat → Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4360000002132) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4360000002132) ec98438_1632_1_63) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4360000002132) ec98438_1632_1_63 (ec98438_1632_1_71 g v T) (ec98438_1632_1_359 g v T i)

@[reducible] noncomputable def ec98438_1632_1_368 :
    Nat :=
  Nat.add ec98438_1632_1_275 ec98438_1632_1_340

@[reducible] noncomputable def ec98438_1632_1_369 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 560000000180400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 560000000180400) ec98438_1632_1_64) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 560000000180400) ec98438_1632_1_64 (ec98438_1632_1_225 g T) (ec98438_1632_1_350 g T)

@[reducible] noncomputable def ec98438_1632_1_371 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g → Nat → Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4360000002132) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4360000002132) ec98438_1632_1_74) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4360000002132) ec98438_1632_1_74 (ec98438_1632_1_75 g v i) (ec98438_1632_1_367 g v T i)

@[reducible] noncomputable def ec98438_1632_1_372 :
    Nat :=
  Nat.add ec98438_1632_1_284 ec98438_1632_1_348

theorem ec98438_1632_1_373 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec98438_1632_1_219 g T) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec98438_1632_1_219 g T)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g))) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) ↦ (ec98438_1632_1_236 g T).2.2.2.2.2.2.2.2.2.2.1 (ec98438_1632_1_365 g T hT)

@[reducible] noncomputable def ec98438_1632_1_374 :
    Nat :=
  Nat.add ec98438_1632_1_320 ec98438_1632_1_347

@[reducible] noncomputable def ec98438_1632_1_375 :
    Nat :=
  Nat.add ec98438_1632_1_354 ec98438_1632_1_312

@[reducible] noncomputable def ec98438_1632_1_376 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g → Nat → Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) ec98438_1632_1_49) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) ec98438_1632_1_49 (ec98438_1632_1_306 g v T i) (ec98438_1632_1_355 g v T i)

@[reducible] noncomputable def ec98438_1632_1_377 :
    Nat :=
  Nat.add ec98438_1632_1_344 ec98438_1632_1_333

theorem ec98438_1632_1_379 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec98438_1632_1_67 (ec98438_1632_1_376 g v T i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec98438_1632_1_67 (ec98438_1632_1_376 g v T i) d t :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 20) ec98438_1632_1_67 (ec98438_1632_1_376 g v T i)

theorem ec98438_1632_1_380 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec98438_1632_1_67 (ec98438_1632_1_376 g v T i) ec98438_1632_1_67 (ec98438_1632_1_376 g v T i) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 20) ec98438_1632_1_67 (ec98438_1632_1_376 g v T i)

@[reducible] noncomputable def ec98438_1632_1_381 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g → Nat → Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec98438_1632_1_67 (ec98438_1632_1_376 g v T i)

theorem ec98438_1632_1_382 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec98438_1632_1_67 (ec98438_1632_1_376 g v T i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec98438_1632_1_67 (ec98438_1632_1_376 g v T i)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec98438_1632_1_67 d) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 20) ec98438_1632_1_67 (ec98438_1632_1_376 g v T i)

@[reducible] noncomputable def ec98438_1632_1_383 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 560000000180400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 560000000180400) ec98438_1632_1_73) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 560000000180400) ec98438_1632_1_73 ec98438_1632_1_186 (ec98438_1632_1_369 g T)

@[reducible] noncomputable def ec98438_1632_1_387 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g → Nat → Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4360000002132) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4360000002132) ec98438_1632_1_86) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4360000002132) ec98438_1632_1_86 ec98438_1632_1_186 (ec98438_1632_1_371 g v T i)

@[reducible] noncomputable def ec98438_1632_1_389 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 560000000180400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 560000000180400) ec98438_1632_1_87) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 560000000180400) ec98438_1632_1_87 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g) (ec98438_1632_1_383 g T)

@[reducible] noncomputable def ec98438_1632_1_390 :
    Nat :=
  Nat.add ec98438_1632_1_358 ec98438_1632_1_329

@[reducible] noncomputable def ec98438_1632_1_391 :
    Nat :=
  Nat.add ec98438_1632_1_351 ec98438_1632_1_343

@[reducible] noncomputable def ec98438_1632_1_392 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g → Nat → Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4360000002132) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4360000002132) ec98438_1632_1_97) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4360000002132) ec98438_1632_1_97 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g) (ec98438_1632_1_387 g v T i)

@[reducible] noncomputable def ec98438_1632_1_394 :
    Nat :=
  Nat.add ec98438_1632_1_334 ec98438_1632_1_368

@[reducible] noncomputable def ec98438_1632_1_396 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 560000000180400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 560000000180400) ec98438_1632_1_98) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 560000000180400) ec98438_1632_1_98 (ec98438_1632_1_151 g) (ec98438_1632_1_389 g T)

@[reducible] noncomputable def ec98438_1632_1_397 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g → Nat → Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4360000002132) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4360000002132) ec98438_1632_1_103) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4360000002132) ec98438_1632_1_103 (ec98438_1632_1_175 g) (ec98438_1632_1_392 g v T i)

@[reducible] noncomputable def ec98438_1632_1_399 :
    Nat :=
  Nat.add ec98438_1632_1_336 ec98438_1632_1_375

@[reducible] noncomputable def ec98438_1632_1_400 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 560000000180400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 560000000180400) ec98438_1632_1_102) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 560000000180400) ec98438_1632_1_102 (ec98438_1632_1_175 g) (ec98438_1632_1_396 g T)

@[reducible] noncomputable def ec98438_1632_1_401 :
    Nat :=
  Nat.add ec98438_1632_1_372 ec98438_1632_1_360

@[reducible] noncomputable def ec98438_1632_1_402 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g → Nat → Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4360000002132) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4360000002132) ec98438_1632_1_104) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4360000002132) ec98438_1632_1_104 (ec98438_1632_1_156 g) (ec98438_1632_1_397 g v T i)

@[reducible] noncomputable def ec98438_1632_1_403 :
    Nat :=
  Nat.add ec98438_1632_1_357 ec98438_1632_1_374

@[reducible] noncomputable def ec98438_1632_1_404 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 560000000180400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 560000000180400) ec98438_1632_1_105) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 560000000180400) ec98438_1632_1_105 (ec98438_1632_1_156 g) (ec98438_1632_1_400 g T)

@[reducible] noncomputable def ec98438_1632_1_405 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g → Nat → Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4360000002132) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4360000002132) ec98438_1632_1_116) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4360000002132) ec98438_1632_1_116 (ec98438_1632_1_232 g T) (ec98438_1632_1_402 g v T i)

@[reducible] noncomputable def ec98438_1632_1_406 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 560000000180400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 560000000180400) ec98438_1632_1_117) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 560000000180400) ec98438_1632_1_117 (ec98438_1632_1_47 T) (ec98438_1632_1_404 g T)

@[reducible] noncomputable def ec98438_1632_1_409 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 560000000180400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 560000000180400) ec98438_1632_1_125) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 560000000180400) ec98438_1632_1_125 (ec98438_1632_1_23 g) (ec98438_1632_1_406 g T)

@[reducible] noncomputable def ec98438_1632_1_410 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g → Nat → Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4360000002132) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4360000002132) ec98438_1632_1_127) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4360000002132) ec98438_1632_1_127 (ec98438_1632_1_180 g) (ec98438_1632_1_405 g v T i)

@[reducible] noncomputable def ec98438_1632_1_411 :
    Nat :=
  Nat.add ec98438_1632_1_391 ec98438_1632_1_377

@[reducible] noncomputable def ec98438_1632_1_412 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g → Nat → Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4360000002132) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4360000002132) ec98438_1632_1_137) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4360000002132) ec98438_1632_1_137 (ec98438_1632_1_47 T) (ec98438_1632_1_410 g v T i)

@[reducible] noncomputable def ec98438_1632_1_413 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 560000000180400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 560000000180400) ec98438_1632_1_136) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 560000000180400) ec98438_1632_1_136 (ec98438_1632_1_260 g T) (ec98438_1632_1_409 g T)

@[reducible] noncomputable def ec98438_1632_1_414 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g → Nat → Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4360000002132) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4360000002132) ec98438_1632_1_141) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4360000002132) ec98438_1632_1_141 (ec98438_1632_1_221 g) (ec98438_1632_1_412 g v T i)

@[reducible] noncomputable def ec98438_1632_1_415 :
    Nat :=
  Nat.add ec98438_1632_1_390 ec98438_1632_1_399

@[reducible] noncomputable def ec98438_1632_1_416 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 560000000180400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 560000000180400) ec98438_1632_1_140) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 560000000180400) ec98438_1632_1_140 (ec98438_1632_1_231 g T) (ec98438_1632_1_413 g T)

@[reducible] noncomputable def ec98438_1632_1_419 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 560000000180400) ec98438_1632_1_146 (ec98438_1632_1_416 g T)

@[reducible] noncomputable def ec98438_1632_1_431 :
    Nat :=
  Nat.add ec98438_1632_1_394 ec98438_1632_1_401

@[reducible] noncomputable def ec98438_1632_1_432 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g → Nat → Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4360000002132) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4360000002132) ec98438_1632_1_142) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4360000002132) ec98438_1632_1_142 (ec98438_1632_1_177 g) (ec98438_1632_1_414 g v T i)

@[reducible] noncomputable def ec98438_1632_1_433 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g → Nat → Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4360000002132) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4360000002132) ec98438_1632_1_149) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4360000002132) ec98438_1632_1_149 (ec98438_1632_1_23 g) (ec98438_1632_1_432 g v T i)

theorem ec98438_1632_1_434 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec98438_1632_1_67 (ec98438_1632_1_376 g v T i) ec98438_1632_1_49 (ec98438_1632_1_355 g v T i) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))) ↦ ec98438_1632_1_379 g v T i ec98438_1632_1_49 (ec98438_1632_1_306 g v T i) (ec98438_1632_1_355 g v T i) (ec98438_1632_1_380 g v T i)

@[reducible] noncomputable def ec98438_1632_1_435 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g → Nat → Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4360000002132) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4360000002132) ec98438_1632_1_168) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4360000002132) ec98438_1632_1_168 (ec98438_1632_1_152 g) (ec98438_1632_1_433 g v T i)

@[reducible] noncomputable def ec98438_1632_1_437 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g → Nat → Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4360000002132) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4360000002132) ec98438_1632_1_184) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4360000002132) ec98438_1632_1_184 (ec98438_1632_1_155 g) (ec98438_1632_1_435 g v T i)

theorem ec98438_1632_1_438 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4360000002132) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4360000002132) ec98438_1632_1_190 (ec98438_1632_1_437 g v T i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4360000002132) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4360000002132) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4360000002132) ec98438_1632_1_190 (ec98438_1632_1_437 g v T i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec98438_1632_1_190 d) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 4360000002132) ec98438_1632_1_190 (ec98438_1632_1_437 g v T i)

theorem ec98438_1632_1_439 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4360000002132) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4360000002132) ec98438_1632_1_190 (ec98438_1632_1_437 g v T i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4360000002132) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4360000002132) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4360000002132) ec98438_1632_1_190 (ec98438_1632_1_437 g v T i)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec98438_1632_1_190 d) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 4360000002132) ec98438_1632_1_190 (ec98438_1632_1_437 g v T i)

theorem ec98438_1632_1_440 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4360000002132) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4360000002132) ec98438_1632_1_190 (ec98438_1632_1_437 g v T i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4360000002132) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4360000002132) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4360000002132) ec98438_1632_1_190 (ec98438_1632_1_437 g v T i) d t :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 4360000002132) ec98438_1632_1_190 (ec98438_1632_1_437 g v T i)

theorem ec98438_1632_1_441 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4360000002132) ec98438_1632_1_190 (ec98438_1632_1_437 g v T i) ec98438_1632_1_190 (ec98438_1632_1_437 g v T i) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 4360000002132) ec98438_1632_1_190 (ec98438_1632_1_437 g v T i)

@[reducible] noncomputable def ec98438_1632_1_442 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g → Nat → Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4360000002132) ec98438_1632_1_190 (ec98438_1632_1_437 g v T i)

theorem ec98438_1632_1_443 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98438_1632_1_442 g v T i) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98438_1632_1_442 g v T i) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98438_1632_1_442 g v T i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec98438_1632_1_442 g v T i)

theorem ec98438_1632_1_444 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98438_1632_1_442 g v T i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98438_1632_1_442 g v T i) y l → @Eq.{1} Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98438_1632_1_442 g v T i) (Nat.add k l) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec98438_1632_1_442 g v T i)

theorem ec98438_1632_1_445 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98438_1632_1_442 g v T i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98438_1632_1_442 g v T i) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98438_1632_1_442 g v T i) (Nat.add k l) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec98438_1632_1_442 g v T i)

theorem ec98438_1632_1_446 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98438_1632_1_442 g v T i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98438_1632_1_442 g v T i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98438_1632_1_442 g v T i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k l) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec98438_1632_1_442 g v T i)

theorem ec98438_1632_1_448 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98438_1632_1_442 g v T i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98438_1632_1_442 g v T i) y l → @Eq.{1} Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98438_1632_1_442 g v T i) (Nat.add k l) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec98438_1632_1_442 g v T i)

theorem ec98438_1632_1_450 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98438_1632_1_442 g v T i) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98438_1632_1_442 g v T i) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98438_1632_1_442 g v T i) (Nat.add k l) (Bool.or s t) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec98438_1632_1_442 g v T i)

@[reducible] noncomputable def ec98438_1632_1_451 :
    Nat :=
  Nat.add ec98438_1632_1_403 ec98438_1632_1_411

theorem ec98438_1632_1_453 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec98438_1632_1_67 (ec98438_1632_1_376 g v T i) ec98438_1632_1_34 (ec98438_1632_1_311 g v T i) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))) ↦ ec98438_1632_1_379 g v T i ec98438_1632_1_34 (ec98438_1632_1_252 g T) (ec98438_1632_1_311 g v T i) (ec98438_1632_1_434 g v T i)

@[reducible] noncomputable def ec98438_1632_1_454 :
    Nat :=
  Nat.add ec98438_1632_1_431 ec98438_1632_1_415

theorem ec98438_1632_1_456 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec98438_1632_1_67 (ec98438_1632_1_376 g v T i) ec98438_1632_1_12 (ec98438_1632_1_270 g T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))) ↦ ec98438_1632_1_379 g v T i ec98438_1632_1_12 (ec98438_1632_1_126 g v T i) (ec98438_1632_1_270 g T) (ec98438_1632_1_453 g v T i)

theorem ec98438_1632_1_457 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec98438_1632_1_67 (ec98438_1632_1_376 g v T i)) (ec98438_1632_1_251 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec98438_1632_1_67 (nat_lit 1)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))) ↦ ec98438_1632_1_382 g v T i (nat_lit 1) (ec98438_1632_1_251 g T) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20)) (ec98438_1632_1_456 g v T i)

theorem ec98438_1632_1_459 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4360000002132) ec98438_1632_1_190 (ec98438_1632_1_437 g v T i) ec98438_1632_1_184 (ec98438_1632_1_435 g v T i) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))) ↦ ec98438_1632_1_440 g v T i ec98438_1632_1_184 (ec98438_1632_1_155 g) (ec98438_1632_1_435 g v T i) (ec98438_1632_1_441 g v T i)

theorem ec98438_1632_1_461 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4360000002132) ec98438_1632_1_190 (ec98438_1632_1_437 g v T i) ec98438_1632_1_168 (ec98438_1632_1_433 g v T i) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))) ↦ ec98438_1632_1_440 g v T i ec98438_1632_1_168 (ec98438_1632_1_152 g) (ec98438_1632_1_433 g v T i) (ec98438_1632_1_459 g v T i)

theorem ec98438_1632_1_465 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4360000002132) ec98438_1632_1_190 (ec98438_1632_1_437 g v T i) ec98438_1632_1_149 (ec98438_1632_1_432 g v T i) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))) ↦ ec98438_1632_1_440 g v T i ec98438_1632_1_149 (ec98438_1632_1_23 g) (ec98438_1632_1_432 g v T i) (ec98438_1632_1_461 g v T i)

theorem ec98438_1632_1_467 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4360000002132) ec98438_1632_1_190 (ec98438_1632_1_437 g v T i) ec98438_1632_1_142 (ec98438_1632_1_414 g v T i) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))) ↦ ec98438_1632_1_440 g v T i ec98438_1632_1_142 (ec98438_1632_1_177 g) (ec98438_1632_1_414 g v T i) (ec98438_1632_1_465 g v T i)

theorem ec98438_1632_1_470 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4360000002132) ec98438_1632_1_190 (ec98438_1632_1_437 g v T i) ec98438_1632_1_141 (ec98438_1632_1_412 g v T i) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))) ↦ ec98438_1632_1_440 g v T i ec98438_1632_1_141 (ec98438_1632_1_221 g) (ec98438_1632_1_412 g v T i) (ec98438_1632_1_467 g v T i)

theorem ec98438_1632_1_473 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98438_1632_1_442 g v T i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec98438_1632_1_177 g) (ec98438_1632_1_23 g)) ec98438_1632_1_348 → @Eq.{1} Real (ec98438_1632_1_221 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec98438_1632_1_177 g) (ec98438_1632_1_23 g)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98438_1632_1_442 g v T i) (Nat.add ec98438_1632_1_284 ec98438_1632_1_348) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))) ↦ ec98438_1632_1_448 g v T i (ec98438_1632_1_221 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec98438_1632_1_177 g) (ec98438_1632_1_23 g)) ec98438_1632_1_284 ec98438_1632_1_348 (ec98438_1632_1_438 g v T i ec98438_1632_1_141 (ec98438_1632_1_221 g) (ec98438_1632_1_412 g v T i) (ec98438_1632_1_467 g v T i))

theorem ec98438_1632_1_479 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4360000002132) ec98438_1632_1_190 (ec98438_1632_1_437 g v T i) ec98438_1632_1_137 (ec98438_1632_1_410 g v T i) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))) ↦ ec98438_1632_1_440 g v T i ec98438_1632_1_137 (ec98438_1632_1_47 T) (ec98438_1632_1_410 g v T i) (ec98438_1632_1_470 g v T i)

theorem ec98438_1632_1_480 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4360000002132) ec98438_1632_1_190 (ec98438_1632_1_437 g v T i)) (ec98438_1632_1_47 T) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec98438_1632_1_190 ec98438_1632_1_137) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))) ↦ ec98438_1632_1_439 g v T i ec98438_1632_1_137 (ec98438_1632_1_47 T) (ec98438_1632_1_410 g v T i) (ec98438_1632_1_470 g v T i)

theorem ec98438_1632_1_481 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4360000002132) ec98438_1632_1_190 (ec98438_1632_1_437 g v T i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec98438_1632_1_47 T)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec98438_1632_1_190 ec98438_1632_1_137) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))) ↦ ec98438_1632_1_438 g v T i ec98438_1632_1_137 (ec98438_1632_1_47 T) (ec98438_1632_1_410 g v T i) (ec98438_1632_1_470 g v T i)

theorem ec98438_1632_1_492 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4360000002132) ec98438_1632_1_190 (ec98438_1632_1_437 g v T i)) (ec98438_1632_1_180 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec98438_1632_1_190 ec98438_1632_1_127) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))) ↦ ec98438_1632_1_439 g v T i ec98438_1632_1_127 (ec98438_1632_1_180 g) (ec98438_1632_1_405 g v T i) (ec98438_1632_1_479 g v T i)

theorem ec98438_1632_1_494 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4360000002132) ec98438_1632_1_190 (ec98438_1632_1_437 g v T i) ec98438_1632_1_127 (ec98438_1632_1_405 g v T i) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))) ↦ ec98438_1632_1_440 g v T i ec98438_1632_1_127 (ec98438_1632_1_180 g) (ec98438_1632_1_405 g v T i) (ec98438_1632_1_479 g v T i)

theorem ec98438_1632_1_507 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98438_1632_1_442 g v T i) (ec98438_1632_1_47 T) ec98438_1632_1_281 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98438_1632_1_442 g v T i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec98438_1632_1_180 g) (ec98438_1632_1_47 T)) (Nat.add ec98438_1632_1_279 ec98438_1632_1_281) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))) ↦ ec98438_1632_1_443 g v T i (ec98438_1632_1_180 g) (ec98438_1632_1_47 T) ec98438_1632_1_279 ec98438_1632_1_281 (ec98438_1632_1_492 g v T i)

theorem ec98438_1632_1_509 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4360000002132) ec98438_1632_1_190 (ec98438_1632_1_437 g v T i)) (ec98438_1632_1_232 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec98438_1632_1_190 ec98438_1632_1_116) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))) ↦ ec98438_1632_1_439 g v T i ec98438_1632_1_116 (ec98438_1632_1_232 g T) (ec98438_1632_1_402 g v T i) (ec98438_1632_1_494 g v T i)

theorem ec98438_1632_1_510 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4360000002132) ec98438_1632_1_190 (ec98438_1632_1_437 g v T i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec98438_1632_1_232 g T)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec98438_1632_1_190 ec98438_1632_1_116) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))) ↦ ec98438_1632_1_438 g v T i ec98438_1632_1_116 (ec98438_1632_1_232 g T) (ec98438_1632_1_402 g v T i) (ec98438_1632_1_494 g v T i)

theorem ec98438_1632_1_511 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4360000002132) ec98438_1632_1_190 (ec98438_1632_1_437 g v T i) ec98438_1632_1_116 (ec98438_1632_1_402 g v T i) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))) ↦ ec98438_1632_1_440 g v T i ec98438_1632_1_116 (ec98438_1632_1_232 g T) (ec98438_1632_1_402 g v T i) (ec98438_1632_1_494 g v T i)

theorem ec98438_1632_1_522 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98438_1632_1_442 g v T i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec98438_1632_1_180 g) (ec98438_1632_1_47 T)) ec98438_1632_1_340 → @Eq.{1} Real (ec98438_1632_1_232 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec98438_1632_1_180 g) (ec98438_1632_1_47 T)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98438_1632_1_442 g v T i) (Nat.add ec98438_1632_1_275 ec98438_1632_1_340) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))) ↦ ec98438_1632_1_448 g v T i (ec98438_1632_1_232 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec98438_1632_1_180 g) (ec98438_1632_1_47 T)) ec98438_1632_1_275 ec98438_1632_1_340 (ec98438_1632_1_510 g v T i)

theorem ec98438_1632_1_524 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4360000002132) ec98438_1632_1_190 (ec98438_1632_1_437 g v T i)) (ec98438_1632_1_156 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec98438_1632_1_190 ec98438_1632_1_104) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))) ↦ ec98438_1632_1_439 g v T i ec98438_1632_1_104 (ec98438_1632_1_156 g) (ec98438_1632_1_397 g v T i) (ec98438_1632_1_511 g v T i)

theorem ec98438_1632_1_526 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4360000002132) ec98438_1632_1_190 (ec98438_1632_1_437 g v T i) ec98438_1632_1_104 (ec98438_1632_1_397 g v T i) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))) ↦ ec98438_1632_1_440 g v T i ec98438_1632_1_104 (ec98438_1632_1_156 g) (ec98438_1632_1_397 g v T i) (ec98438_1632_1_511 g v T i)

theorem ec98438_1632_1_527 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98438_1632_1_442 g v T i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec98438_1632_1_177 g) (ec98438_1632_1_23 g)) (Nat.add ec98438_1632_1_286 ec98438_1632_1_290) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))) ↦ ec98438_1632_1_443 g v T i (ec98438_1632_1_177 g) (ec98438_1632_1_23 g) ec98438_1632_1_286 ec98438_1632_1_290 (ec98438_1632_1_439 g v T i ec98438_1632_1_142 (ec98438_1632_1_177 g) (ec98438_1632_1_414 g v T i) (ec98438_1632_1_465 g v T i)) (ec98438_1632_1_439 g v T i ec98438_1632_1_149 (ec98438_1632_1_23 g) (ec98438_1632_1_432 g v T i) (ec98438_1632_1_461 g v T i))

theorem ec98438_1632_1_536 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4360000002132) ec98438_1632_1_190 (ec98438_1632_1_437 g v T i) ec98438_1632_1_103 (ec98438_1632_1_392 g v T i) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))) ↦ ec98438_1632_1_440 g v T i ec98438_1632_1_103 (ec98438_1632_1_175 g) (ec98438_1632_1_392 g v T i) (ec98438_1632_1_526 g v T i)

theorem ec98438_1632_1_537 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4360000002132) ec98438_1632_1_190 (ec98438_1632_1_437 g v T i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec98438_1632_1_175 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec98438_1632_1_190 ec98438_1632_1_103) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))) ↦ ec98438_1632_1_438 g v T i ec98438_1632_1_103 (ec98438_1632_1_175 g) (ec98438_1632_1_392 g v T i) (ec98438_1632_1_526 g v T i)

theorem ec98438_1632_1_542 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98438_1632_1_442 g v T i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec98438_1632_1_47 T)) ec98438_1632_1_282 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98438_1632_1_442 g v T i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec98438_1632_1_175 g) (ec98438_1632_1_47 T))) (Nat.add ec98438_1632_1_267 ec98438_1632_1_282) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))) ↦ ec98438_1632_1_446 g v T i (ec98438_1632_1_175 g) (ec98438_1632_1_47 T) ec98438_1632_1_267 ec98438_1632_1_282 (ec98438_1632_1_537 g v T i)

theorem ec98438_1632_1_544 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4360000002132) ec98438_1632_1_190 (ec98438_1632_1_437 g v T i) ec98438_1632_1_97 (ec98438_1632_1_387 g v T i) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))) ↦ ec98438_1632_1_440 g v T i ec98438_1632_1_97 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g) (ec98438_1632_1_387 g v T i) (ec98438_1632_1_536 g v T i)

theorem ec98438_1632_1_546 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4360000002132) ec98438_1632_1_190 (ec98438_1632_1_437 g v T i)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec98438_1632_1_190 ec98438_1632_1_97) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))) ↦ ec98438_1632_1_439 g v T i ec98438_1632_1_97 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g) (ec98438_1632_1_387 g v T i) (ec98438_1632_1_536 g v T i)

theorem ec98438_1632_1_553 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98438_1632_1_442 g v T i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 300) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g)) (Nat.mul (nat_lit 300) ec98438_1632_1_258) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec98438_1632_1_442 g v T i) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g) ec98438_1632_1_258 (nat_lit 300) (ec98438_1632_1_546 g v T i)

theorem ec98438_1632_1_556 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4360000002132) ec98438_1632_1_190 (ec98438_1632_1_437 g v T i) ec98438_1632_1_86 (ec98438_1632_1_371 g v T i) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))) ↦ ec98438_1632_1_440 g v T i ec98438_1632_1_86 ec98438_1632_1_186 (ec98438_1632_1_371 g v T i) (ec98438_1632_1_544 g v T i)

theorem ec98438_1632_1_559 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98438_1632_1_442 g v T i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec98438_1632_1_29 g))) ec98438_1632_1_263 :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec98438_1632_1_442 g v T i) (ec98438_1632_1_29 g) ec98438_1632_1_263 (ec98438_1632_1_553 g v T i)

theorem ec98438_1632_1_561 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4360000002132) ec98438_1632_1_190 (ec98438_1632_1_437 g v T i)) (ec98438_1632_1_75 g v i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec98438_1632_1_190 ec98438_1632_1_74) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))) ↦ ec98438_1632_1_439 g v T i ec98438_1632_1_74 (ec98438_1632_1_75 g v i) (ec98438_1632_1_367 g v T i) (ec98438_1632_1_556 g v T i)

theorem ec98438_1632_1_562 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4360000002132) ec98438_1632_1_190 (ec98438_1632_1_437 g v T i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec98438_1632_1_75 g v i)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec98438_1632_1_190 ec98438_1632_1_74) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))) ↦ ec98438_1632_1_438 g v T i ec98438_1632_1_74 (ec98438_1632_1_75 g v i) (ec98438_1632_1_367 g v T i) (ec98438_1632_1_556 g v T i)

theorem ec98438_1632_1_563 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4360000002132) ec98438_1632_1_190 (ec98438_1632_1_437 g v T i) ec98438_1632_1_74 (ec98438_1632_1_367 g v T i) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))) ↦ ec98438_1632_1_440 g v T i ec98438_1632_1_74 (ec98438_1632_1_75 g v i) (ec98438_1632_1_367 g v T i) (ec98438_1632_1_556 g v T i)

theorem ec98438_1632_1_565 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98438_1632_1_442 g v T i) (ec98438_1632_1_156 g) ec98438_1632_1_272 → @Eq.{1} Real (ec98438_1632_1_156 g) (ec98438_1632_1_40 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98438_1632_1_442 g v T i) (Nat.add ec98438_1632_1_263 ec98438_1632_1_272) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))) ↦ ec98438_1632_1_444 g v T i (ec98438_1632_1_40 g) (ec98438_1632_1_156 g) ec98438_1632_1_263 ec98438_1632_1_272 (ec98438_1632_1_559 g v T i)

theorem ec98438_1632_1_567 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98438_1632_1_442 g v T i) (ec98438_1632_1_221 g) ec98438_1632_1_283 → @LE.le.{0} Real Real.instLE (ec98438_1632_1_75 g v i) (ec98438_1632_1_221 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98438_1632_1_442 g v T i) (Nat.add ec98438_1632_1_240 ec98438_1632_1_283) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))) ↦ ec98438_1632_1_445 g v T i (ec98438_1632_1_75 g v i) (ec98438_1632_1_221 g) ec98438_1632_1_240 ec98438_1632_1_283 (ec98438_1632_1_562 g v T i)

theorem ec98438_1632_1_568 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4360000002132) ec98438_1632_1_190 (ec98438_1632_1_437 g v T i) ec98438_1632_1_63 (ec98438_1632_1_359 g v T i) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))) ↦ ec98438_1632_1_440 g v T i ec98438_1632_1_63 (ec98438_1632_1_71 g v T) (ec98438_1632_1_359 g v T i) (ec98438_1632_1_563 g v T i)

theorem ec98438_1632_1_569 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4360000002132) ec98438_1632_1_190 (ec98438_1632_1_437 g v T i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec98438_1632_1_71 g v T)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec98438_1632_1_190 ec98438_1632_1_63) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))) ↦ ec98438_1632_1_438 g v T i ec98438_1632_1_63 (ec98438_1632_1_71 g v T) (ec98438_1632_1_359 g v T i) (ec98438_1632_1_563 g v T i)

theorem ec98438_1632_1_570 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4360000002132) ec98438_1632_1_190 (ec98438_1632_1_437 g v T i)) (ec98438_1632_1_71 g v T) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec98438_1632_1_190 ec98438_1632_1_63) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))) ↦ ec98438_1632_1_439 g v T i ec98438_1632_1_63 (ec98438_1632_1_71 g v T) (ec98438_1632_1_359 g v T i) (ec98438_1632_1_563 g v T i)

theorem ec98438_1632_1_577 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98438_1632_1_442 g v T i) (ec98438_1632_1_75 g v i) ec98438_1632_1_241 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98438_1632_1_442 g v T i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec98438_1632_1_71 g v T) (ec98438_1632_1_75 g v i)) (Nat.add ec98438_1632_1_238 ec98438_1632_1_241) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))) ↦ ec98438_1632_1_443 g v T i (ec98438_1632_1_71 g v T) (ec98438_1632_1_75 g v i) ec98438_1632_1_238 ec98438_1632_1_241 (ec98438_1632_1_570 g v T i)

theorem ec98438_1632_1_578 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4360000002132) ec98438_1632_1_190 (ec98438_1632_1_437 g v T i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec98438_1632_1_134 g v T i)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec98438_1632_1_190 ec98438_1632_1_55) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))) ↦ ec98438_1632_1_438 g v T i ec98438_1632_1_55 (ec98438_1632_1_134 g v T i) (ec98438_1632_1_338 g T) (ec98438_1632_1_568 g v T i)

theorem ec98438_1632_1_579 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4360000002132) ec98438_1632_1_190 (ec98438_1632_1_437 g v T i) ec98438_1632_1_55 (ec98438_1632_1_338 g T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))) ↦ ec98438_1632_1_440 g v T i ec98438_1632_1_55 (ec98438_1632_1_134 g v T i) (ec98438_1632_1_338 g T) (ec98438_1632_1_568 g v T i)

theorem ec98438_1632_1_580 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4360000002132) ec98438_1632_1_190 (ec98438_1632_1_437 g v T i)) (ec98438_1632_1_134 g v T i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec98438_1632_1_190 ec98438_1632_1_55) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))) ↦ ec98438_1632_1_439 g v T i ec98438_1632_1_55 (ec98438_1632_1_134 g v T i) (ec98438_1632_1_338 g T) (ec98438_1632_1_568 g v T i)

theorem ec98438_1632_1_581 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98438_1632_1_442 g v T i) (ec98438_1632_1_232 g T) ec98438_1632_1_276 → @LE.le.{0} Real Real.instLE (ec98438_1632_1_71 g v T) (ec98438_1632_1_232 g T) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98438_1632_1_442 g v T i) (Nat.add ec98438_1632_1_237 ec98438_1632_1_276) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))) ↦ ec98438_1632_1_445 g v T i (ec98438_1632_1_71 g v T) (ec98438_1632_1_232 g T) ec98438_1632_1_237 ec98438_1632_1_276 (ec98438_1632_1_569 g v T i)

theorem ec98438_1632_1_585 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4360000002132) ec98438_1632_1_190 (ec98438_1632_1_437 g v T i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec98438_1632_1_225 g T)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec98438_1632_1_190 ec98438_1632_1_43) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))) ↦ ec98438_1632_1_438 g v T i ec98438_1632_1_43 (ec98438_1632_1_225 g T) (ec98438_1632_1_291 g T) (ec98438_1632_1_579 g v T i)

theorem ec98438_1632_1_586 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4360000002132) ec98438_1632_1_190 (ec98438_1632_1_437 g v T i)) (ec98438_1632_1_225 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec98438_1632_1_190 ec98438_1632_1_43) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))) ↦ ec98438_1632_1_439 g v T i ec98438_1632_1_43 (ec98438_1632_1_225 g T) (ec98438_1632_1_291 g T) (ec98438_1632_1_579 g v T i)

theorem ec98438_1632_1_587 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4360000002132) ec98438_1632_1_190 (ec98438_1632_1_437 g v T i) ec98438_1632_1_43 (ec98438_1632_1_291 g T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))) ↦ ec98438_1632_1_440 g v T i ec98438_1632_1_43 (ec98438_1632_1_225 g T) (ec98438_1632_1_291 g T) (ec98438_1632_1_579 g v T i)

theorem ec98438_1632_1_588 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98438_1632_1_442 g v T i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec98438_1632_1_71 g v T) (ec98438_1632_1_75 g v i)) ec98438_1632_1_321 → @Eq.{1} Real (ec98438_1632_1_134 g v T i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec98438_1632_1_71 g v T) (ec98438_1632_1_75 g v i)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98438_1632_1_442 g v T i) (Nat.add ec98438_1632_1_227 ec98438_1632_1_321) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))) ↦ ec98438_1632_1_448 g v T i (ec98438_1632_1_134 g v T i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec98438_1632_1_71 g v T) (ec98438_1632_1_75 g v i)) ec98438_1632_1_227 ec98438_1632_1_321 (ec98438_1632_1_578 g v T i)

theorem ec98438_1632_1_595 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4360000002132) ec98438_1632_1_190 (ec98438_1632_1_437 g v T i)) (ec98438_1632_1_259 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec98438_1632_1_190 ec98438_1632_1_9) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))) ↦ ec98438_1632_1_439 g v T i ec98438_1632_1_9 (ec98438_1632_1_259 g T) ec98438_1632_1_72 (ec98438_1632_1_587 g v T i)

theorem ec98438_1632_1_596 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4360000002132) ec98438_1632_1_190 (ec98438_1632_1_437 g v T i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec98438_1632_1_259 g T)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec98438_1632_1_190 ec98438_1632_1_9) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))) ↦ ec98438_1632_1_438 g v T i ec98438_1632_1_9 (ec98438_1632_1_259 g T) ec98438_1632_1_72 (ec98438_1632_1_587 g v T i)

theorem ec98438_1632_1_599 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98438_1632_1_442 g v T i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec98438_1632_1_23 g)) ec98438_1632_1_289 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98438_1632_1_442 g v T i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec98438_1632_1_225 g T) (ec98438_1632_1_23 g))) (Nat.add ec98438_1632_1_220 ec98438_1632_1_289) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))) ↦ ec98438_1632_1_446 g v T i (ec98438_1632_1_225 g T) (ec98438_1632_1_23 g) ec98438_1632_1_220 ec98438_1632_1_289 (ec98438_1632_1_585 g v T i)

theorem ec98438_1632_1_600 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98438_1632_1_442 g v T i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec98438_1632_1_180 g) (ec98438_1632_1_47 T)) (Nat.add ec98438_1632_1_279 ec98438_1632_1_281) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))) ↦ ec98438_1632_1_507 g v T i (ec98438_1632_1_480 g v T i)

theorem ec98438_1632_1_605 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98438_1632_1_442 g v T i) (ec98438_1632_1_134 g v T i) ec98438_1632_1_226 → @LE.le.{0} Real Real.instLE (ec98438_1632_1_259 g T) (ec98438_1632_1_134 g v T i) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98438_1632_1_442 g v T i) (Nat.add ec98438_1632_1_206 ec98438_1632_1_226) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))) ↦ ec98438_1632_1_445 g v T i (ec98438_1632_1_259 g T) (ec98438_1632_1_134 g v T i) ec98438_1632_1_206 ec98438_1632_1_226 (ec98438_1632_1_596 g v T i)

theorem ec98438_1632_1_607 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))), @Eq.{1} Real (ec98438_1632_1_221 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec98438_1632_1_177 g) (ec98438_1632_1_23 g)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98438_1632_1_442 g v T i) (Nat.add ec98438_1632_1_284 ec98438_1632_1_348) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))) ↦ ec98438_1632_1_473 g v T i (ec98438_1632_1_527 g v T i)

theorem ec98438_1632_1_608 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98438_1632_1_442 g v T i) (Nat.add ec98438_1632_1_284 ec98438_1632_1_348) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))) ↦ ec98438_1632_1_607 g v T i ((ec98438_1632_1_185 g).2.2.2.2.2.2.2.2.2.2.1 ((ec98438_1632_1_185 g).1 (ec98438_1632_1_163 g).1 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height_pos g)))

theorem ec98438_1632_1_614 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98438_1632_1_442 g v T i) ec98438_1632_1_360 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98438_1632_1_442 g v T i) (Nat.add ec98438_1632_1_372 ec98438_1632_1_360) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))) ↦ ec98438_1632_1_450 g v T i ec98438_1632_1_372 ec98438_1632_1_360 Bool.false Bool.false (ec98438_1632_1_608 g v T i)

theorem ec98438_1632_1_622 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98438_1632_1_442 g v T i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec98438_1632_1_175 g) (ec98438_1632_1_47 T))) (Nat.add ec98438_1632_1_267 ec98438_1632_1_282) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))) ↦ ec98438_1632_1_542 g v T i (ec98438_1632_1_481 g v T i)

theorem ec98438_1632_1_625 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98438_1632_1_442 g v T i) (ec98438_1632_1_225 g T) ec98438_1632_1_212 → @Eq.{1} Real (ec98438_1632_1_225 g T) (ec98438_1632_1_204 g T) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98438_1632_1_442 g v T i) (Nat.add ec98438_1632_1_337 ec98438_1632_1_212) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))) ↦ ec98438_1632_1_444 g v T i (ec98438_1632_1_204 g T) (ec98438_1632_1_225 g T) ec98438_1632_1_337 ec98438_1632_1_212 (ec98438_1632_1_622 g v T i)

theorem ec98438_1632_1_629 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))), @LE.le.{0} Real Real.instLE (ec98438_1632_1_75 g v i) (ec98438_1632_1_221 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98438_1632_1_442 g v T i) (Nat.add ec98438_1632_1_240 ec98438_1632_1_283) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))) ↦ ec98438_1632_1_567 g v T i (ec98438_1632_1_439 g v T i ec98438_1632_1_141 (ec98438_1632_1_221 g) (ec98438_1632_1_412 g v T i) (ec98438_1632_1_467 g v T i))

theorem ec98438_1632_1_630 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98438_1632_1_442 g v T i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec98438_1632_1_225 g T) (ec98438_1632_1_23 g))) (Nat.add ec98438_1632_1_220 ec98438_1632_1_289) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))) ↦ ec98438_1632_1_599 g v T i (ec98438_1632_1_438 g v T i ec98438_1632_1_149 (ec98438_1632_1_23 g) (ec98438_1632_1_432 g v T i) (ec98438_1632_1_461 g v T i))

theorem ec98438_1632_1_633 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98438_1632_1_442 g v T i) (ec98438_1632_1_259 g T) ec98438_1632_1_207 → @Eq.{1} Real (ec98438_1632_1_259 g T) (ec98438_1632_1_245 g T) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98438_1632_1_442 g v T i) (Nat.add ec98438_1632_1_335 ec98438_1632_1_207) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))) ↦ ec98438_1632_1_444 g v T i (ec98438_1632_1_245 g T) (ec98438_1632_1_259 g T) ec98438_1632_1_335 ec98438_1632_1_207 (ec98438_1632_1_630 g v T i)

theorem ec98438_1632_1_641 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))), @Eq.{1} Real (ec98438_1632_1_156 g) (ec98438_1632_1_40 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98438_1632_1_442 g v T i) (Nat.add ec98438_1632_1_263 ec98438_1632_1_272) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))) ↦ ec98438_1632_1_565 g v T i (ec98438_1632_1_524 g v T i)

theorem ec98438_1632_1_642 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98438_1632_1_442 g v T i) (Nat.add ec98438_1632_1_263 ec98438_1632_1_272) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))) ↦ ec98438_1632_1_641 g v T i (ec98438_1632_1_314 g)

theorem ec98438_1632_1_643 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))), @LE.le.{0} Real Real.instLE (ec98438_1632_1_71 g v T) (ec98438_1632_1_232 g T) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98438_1632_1_442 g v T i) (Nat.add ec98438_1632_1_237 ec98438_1632_1_276) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))) ↦ ec98438_1632_1_581 g v T i (ec98438_1632_1_509 g v T i)

theorem ec98438_1632_1_644 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98438_1632_1_442 g v T i) ec98438_1632_1_368 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98438_1632_1_442 g v T i) (Nat.add ec98438_1632_1_334 ec98438_1632_1_368) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))) ↦ ec98438_1632_1_450 g v T i ec98438_1632_1_334 ec98438_1632_1_368 Bool.false Bool.false (ec98438_1632_1_642 g v T i)

theorem ec98438_1632_1_650 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))), @Eq.{1} Real (ec98438_1632_1_232 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec98438_1632_1_180 g) (ec98438_1632_1_47 T)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98438_1632_1_442 g v T i) (Nat.add ec98438_1632_1_275 ec98438_1632_1_340) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))) ↦ ec98438_1632_1_522 g v T i (ec98438_1632_1_600 g v T i)

theorem ec98438_1632_1_651 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → ∀ (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98438_1632_1_442 g v T i) (Nat.add ec98438_1632_1_275 ec98438_1632_1_340) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))) ↦ ec98438_1632_1_650 g v T i ((ec98438_1632_1_196 g T).2.2.2.2.2.2.2.2.2.2.1 ((ec98438_1632_1_196 g T).1 (ec98438_1632_1_165 g).1 (ec98438_1632_1_269 T hT)))

theorem ec98438_1632_1_654 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98438_1632_1_442 g v T i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec98438_1632_1_71 g v T) (ec98438_1632_1_75 g v i)) (Nat.add ec98438_1632_1_238 ec98438_1632_1_241) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))) ↦ ec98438_1632_1_577 g v T i (ec98438_1632_1_561 g v T i)

theorem ec98438_1632_1_660 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))), @LE.le.{0} Real Real.instLE (ec98438_1632_1_259 g T) (ec98438_1632_1_134 g v T i) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98438_1632_1_442 g v T i) (Nat.add ec98438_1632_1_206 ec98438_1632_1_226) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))) ↦ ec98438_1632_1_605 g v T i (ec98438_1632_1_580 g v T i)

theorem ec98438_1632_1_663 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))), @Eq.{1} Real (ec98438_1632_1_225 g T) (ec98438_1632_1_204 g T) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98438_1632_1_442 g v T i) (Nat.add ec98438_1632_1_337 ec98438_1632_1_212) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))) ↦ ec98438_1632_1_625 g v T i (ec98438_1632_1_586 g v T i)

theorem ec98438_1632_1_664 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → ∀ (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98438_1632_1_442 g v T i) (Nat.add ec98438_1632_1_337 ec98438_1632_1_212) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))) ↦ ec98438_1632_1_663 g v T i (ec98438_1632_1_363 g T hT)

theorem ec98438_1632_1_665 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))), @Eq.{1} Real (ec98438_1632_1_259 g T) (ec98438_1632_1_245 g T) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98438_1632_1_442 g v T i) (Nat.add ec98438_1632_1_335 ec98438_1632_1_207) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))) ↦ ec98438_1632_1_633 g v T i (ec98438_1632_1_595 g v T i)

theorem ec98438_1632_1_666 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → ∀ (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98438_1632_1_442 g v T i) (Nat.add ec98438_1632_1_335 ec98438_1632_1_207) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))) ↦ ec98438_1632_1_665 g v T i (ec98438_1632_1_373 g T hT)

theorem ec98438_1632_1_668 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → ∀ (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98438_1632_1_442 g v T i) ec98438_1632_1_329 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98438_1632_1_442 g v T i) (Nat.add ec98438_1632_1_358 ec98438_1632_1_329) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))) ↦ ec98438_1632_1_450 g v T i ec98438_1632_1_358 ec98438_1632_1_329 Bool.false Bool.false (ec98438_1632_1_666 g v T hT i)

theorem ec98438_1632_1_671 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))), @Eq.{1} Real (ec98438_1632_1_134 g v T i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec98438_1632_1_71 g v T) (ec98438_1632_1_75 g v i)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98438_1632_1_442 g v T i) (Nat.add ec98438_1632_1_227 ec98438_1632_1_321) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))) ↦ ec98438_1632_1_588 g v T i (ec98438_1632_1_654 g v T i)

theorem ec98438_1632_1_678 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → ∀ (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98438_1632_1_442 g v T i) (Nat.add ec98438_1632_1_334 ec98438_1632_1_368) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))) ↦ ec98438_1632_1_644 g v T i (ec98438_1632_1_651 g v T hT i)

theorem ec98438_1632_1_680 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → ∀ (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98438_1632_1_442 g v T i) ec98438_1632_1_401 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98438_1632_1_442 g v T i) (Nat.add ec98438_1632_1_394 ec98438_1632_1_401) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))) ↦ ec98438_1632_1_450 g v T i ec98438_1632_1_394 ec98438_1632_1_401 Bool.false Bool.false (ec98438_1632_1_678 g v T hT i)

theorem ec98438_1632_1_681 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → ∀ (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98438_1632_1_442 g v T i) (Nat.add ec98438_1632_1_372 ec98438_1632_1_360) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))) ↦ ec98438_1632_1_614 g v T i (ec98438_1632_1_664 g v T hT i)

@[reducible] noncomputable def ec98438_1632_1_699 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec98438_1632_1_251 g T

@[reducible] noncomputable def ec98438_1632_1_700 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec98438_1632_1_252 g T

@[reducible] noncomputable def ec98438_1632_1_701 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) ↦ ec98438_1632_1_56 g v T

@[reducible] noncomputable def ec98438_1632_1_702 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g → Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g)) → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))) ↦ ec98438_1632_1_68 g v i

@[reducible] noncomputable def ec98438_1632_1_705 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g → Nat → Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g)) → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))) ↦ ec98438_1632_1_126 g v T i

@[reducible] noncomputable def ec98438_1632_1_706 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g → Nat → Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g)) → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))) ↦ ec98438_1632_1_306 g v T i

@[reducible] noncomputable def ec98438_1632_1_708 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g → Nat → Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) ec98438_1632_1_49) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))) ↦ ec98438_1632_1_376 g v T i

@[reducible] noncomputable def ec98438_1632_1_719 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (T : Nat) → Matrix.{0, 0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Deep g T) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Col g T) Int → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Col g T → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Deep g T → Int :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (M : Matrix.{0, 0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Deep g T) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Col g T) Int) (c : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Col g T) (j : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Deep g T) ↦ M j c

@[reducible] noncomputable def ec98438_1632_1_720 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (T : Nat) → Matrix.{0, 0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Deep g T) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Col g T) Int → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Col g T → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Deep g T → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (M : Matrix.{0, 0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Deep g T) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Col g T) Int) (c : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Col g T) (j : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Deep g T) ↦ ec98438_1632_1_80 (ec98438_1632_1_719 g T M c j)

@[reducible] noncomputable def ec98438_1632_1_721 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g → Nat → Nat :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) ↦ ec98438_1632_1_42 g v T

@[reducible] noncomputable def ec98438_1632_1_722 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g → Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g)) → Nat :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))) ↦ ec98438_1632_1_19 g v i

@[reducible] noncomputable def ec98438_1632_1_723 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g → Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g)) → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))) ↦ ec98438_1632_1_48 g v i

@[reducible] noncomputable def ec98438_1632_1_724 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g → Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g)) → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))) ↦ ec98438_1632_1_95 g v i

@[reducible] noncomputable def ec98438_1632_1_725 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g → Nat → Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g)) → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))) ↦ ec98438_1632_1_218 g v T i

@[reducible] noncomputable def ec98438_1632_1_726 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g → Nat → Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g)) → Int :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))) ↦ ec98438_1632_1_129 g v T i

@[reducible] noncomputable def ec98438_1632_1_727 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g → Nat → Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g)) → Int :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))) ↦ ec98438_1632_1_133 g v T i

@[reducible] noncomputable def ec98438_1632_1_728 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g → Nat → Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g)) → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))) ↦ ec98438_1632_1_132 g v T i

@[reducible] noncomputable def ec98438_1632_1_730 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g → Nat → Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g)) → Int :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))) ↦ ec98438_1632_1_179 g v T i

@[reducible] noncomputable def ec98438_1632_1_731 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g → Nat → Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g)) → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))) ↦ ec98438_1632_1_131 g v T i

@[reducible] noncomputable def ec98438_1632_1_732 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g → Nat → Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g)) → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))) ↦ ec98438_1632_1_178 g v T i

@[reducible] noncomputable def ec98438_1632_1_733 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g → Nat → Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g)) → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))) ↦ ec98438_1632_1_139 g v T i

@[reducible] noncomputable def ec98438_1632_1_734 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g → Nat → Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g)) → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))) ↦ ec98438_1632_1_138 g v T i

@[reducible] noncomputable def ec98438_1632_1_735 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g → Nat → Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g)) → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))) ↦ ec98438_1632_1_161 g v T i

@[reducible] noncomputable def ec98438_1632_1_736 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g → Nat → Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g)) → Int :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))) ↦ ec98438_1632_1_162 g v T i

@[reducible] noncomputable def ec98438_1632_1_737 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g → (T : Nat) → Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g)) → Bool → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Row g T → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Deep g T → Int :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))) (a : Bool) (b : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Row g T) (j : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Deep g T) ↦ ec98438_1632_1_61 g v T i a b j

@[reducible] noncomputable def ec98438_1632_1_738 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g → (T : Nat) → Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g)) → Bool → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Row g T → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Deep g T → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))) (a : Bool) (b : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Row g T) (j : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Deep g T) ↦ ec98438_1632_1_80 (ec98438_1632_1_737 g v T i a b j)

@[reducible] noncomputable def ec98438_1632_1_739 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g → (T : Nat) → Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g)) → Bool → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Row g T → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Deep g T → Real → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))) (a : Bool) (b : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Row g T) (j : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Deep g T) ↦ ec98438_1632_1_52 (ec98438_1632_1_738 g v T i a b j)

@[reducible] noncomputable def ec98438_1632_1_740 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (T : Nat) → Matrix.{0, 0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Deep g T) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Col g T) Int → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Col g T → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Deep g T → Int :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (M : Matrix.{0, 0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Deep g T) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Col g T) Int) (c : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Col g T) (j : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Deep g T) ↦ M j c

@[reducible] noncomputable def ec98438_1632_1_741 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g → Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g)) → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))) ↦ ec98438_1632_1_724 g v i

@[reducible] noncomputable def ec98438_1632_1_742 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g → Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g)) → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))) ↦ ec98438_1632_1_723 g v i

@[reducible] noncomputable def ec98438_1632_1_743 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g → Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g)) → Nat :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))) ↦ ec98438_1632_1_722 g v i

@[reducible] noncomputable def ec98438_1632_1_744 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g → Nat → Nat :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) ↦ ec98438_1632_1_721 g v T

@[reducible] noncomputable def ec98438_1632_1_746 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g → Nat → Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g)) → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))) ↦ ec98438_1632_1_732 g v T i

@[reducible] noncomputable def ec98438_1632_1_747 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g → Nat → Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g)) → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))) ↦ ec98438_1632_1_725 g v T i

@[reducible] noncomputable def ec98438_1632_1_748 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g → Nat → Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g)) → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))) ↦ ec98438_1632_1_731 g v T i

@[reducible] noncomputable def ec98438_1632_1_749 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (T : Nat) → Matrix.{0, 0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Deep g T) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Col g T) Int → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Col g T → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Deep g T → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (M : Matrix.{0, 0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Deep g T) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Col g T) Int) (c : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Col g T) (j : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Deep g T) ↦ ec98438_1632_1_21 (ec98438_1632_1_17 (ec98438_1632_1_740 g T M c j))

@[reducible] noncomputable def ec98438_1632_1_750 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g → Nat → Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g)) → Int :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))) ↦ ec98438_1632_1_727 g v T i

@[reducible] noncomputable def ec98438_1632_1_751 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g → Nat → Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g)) → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))) ↦ ec98438_1632_1_733 g v T i

@[reducible] noncomputable def ec98438_1632_1_752 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g → Nat → Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g)) → Int :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))) ↦ ec98438_1632_1_726 g v T i

@[reducible] noncomputable def ec98438_1632_1_753 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g → Nat → Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g)) → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))) ↦ ec98438_1632_1_734 g v T i

@[reducible] noncomputable def ec98438_1632_1_754 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g → Nat → Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g)) → Int :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))) ↦ ec98438_1632_1_736 g v T i

@[reducible] noncomputable def ec98438_1632_1_755 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g → Nat → Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g)) → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))) ↦ ec98438_1632_1_735 g v T i

@[reducible] noncomputable def ec98438_1632_1_756 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g → Nat → Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g)) → Int :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))) ↦ ec98438_1632_1_730 g v T i

@[reducible] noncomputable def ec98438_1632_1_757 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g → Nat → Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g)) → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g))) ↦ ec98438_1632_1_728 g v T i

@[reducible] noncomputable def ec98438_1632_1_758 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (T : Nat) → Matrix.{0, 0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Deep g T) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Col g T) Int → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Col g T → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Deep g T → Real → Prop :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (M : Matrix.{0, 0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Deep g T) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Col g T) Int) (c : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Col g T) (j : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Deep g T) ↦ ec98438_1632_1_13 (ec98438_1632_1_749 g T M c j)

@[reducible] noncomputable def ec98438_1632_1_759 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (T : Nat) → Matrix.{0, 0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Deep g T) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Col g T) Int → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Col g T → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Deep g T → Int :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (M : Matrix.{0, 0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Deep g T) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Col g T) Int) (c : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Col g T) (j : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Deep g T) ↦ @abs.{0} Int instLatticeInt Int.instAddGroup (ec98438_1632_1_740 g T M c j)

@[reducible] noncomputable def ec98438_1632_1_760 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (T : Nat) → Matrix.{0, 0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Deep g T) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Col g T) Int → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Col g T → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Deep g T → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (M : Matrix.{0, 0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Deep g T) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Col g T) Int) (c : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Col g T) (j : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Deep g T) ↦ ec98438_1632_1_54 (ec98438_1632_1_759 g T M c j)

@[reducible] noncomputable def ec98438_1632_1_761 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (T : Nat) → Matrix.{0, 0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Deep g T) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Col g T) Int → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Col g T → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Deep g T → Real → Prop :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (M : Matrix.{0, 0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Deep g T) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Col g T) Int) (c : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Col g T) (j : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Deep g T) ↦ ec98438_1632_1_13 (ec98438_1632_1_760 g T M c j)

@[reducible] noncomputable def ec98438_1632_1_762 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (T : Nat) → Matrix.{0, 0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Deep g T) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Col g T) Int → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Col g T → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Deep g T → Int → Prop :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (M : Matrix.{0, 0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Deep g T) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Col g T) Int) (c : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Col g T) (j : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Deep g T) ↦ @LE.le.{0} Int Int.instLEInt (ec98438_1632_1_759 g T M c j)

end OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_TransportParameters
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatMstar _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatN _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatN_1 _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderZ _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Quantitative bounds for simultaneous transport

A cost `d` bounds the leakage and, after multiplication by the rate
at the given label, the logarithm of each absolute row sum. These
bounds add under composition.

The hierarchy bounds `S^300` by `X`, `exp (10000 * X)` by `H`, and
`H²` by `log q`. We use `span P a` for `exp (-a * X) * H`. In particular
`span P 388` bounds the log size of the helper values.
-/

section
noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport

open OAI.NumberTheory.ABC Decoder Transport Real

variable (P : ProbeParameters)

lemma prime_bounds {i : Label P} (hi : i ≠ P.star) :
    0 < P.prime i ∧
    span P 400 ≤ log (P.prime i) ∧ log (P.prime i) ≤ span P 399 :=
  ⟨(P.prime_prime i hi).pos, P.prime_lo i hi, P.prime_hi i hi⟩

namespace Setup

variable {P} (C : Setup P)

theorem ec74239_2838_1_4 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), @LE.le.{0} Real Real.instLE (@Nat.cast.{0} Real Real.instNatCast (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup.T P C)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@OfNat.ofNat.{0} Real (nat_lit 2) (@instOfNatAtLeastTwo.{0} Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (OAI.NumberTheory.ABC.Scale.gamma (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P))) (@Nat.cast.{0} Real Real.instNatCast (OAI.NumberTheory.ABC.Scale.n (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P)))) (@Nat.cast.{0} Real Real.instNatCast (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup.q P C))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup.Thi P C

@[reducible] noncomputable def ec74239_2838_1_35 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec74239_2838_1_22

@[reducible] noncomputable def ec74239_2838_1_45 :
    Nat :=
  ec74239_2838_1_35 (nat_lit 1)

@[reducible] noncomputable def ec74239_2838_1_55 :
    Nat :=
  ec74239_2838_1_35 ec74239_2838_1_7

@[reducible] noncomputable def ec74239_2838_1_58 :
    Nat :=
  Nat.add (nat_lit 0) ec74239_2838_1_45

@[reducible] noncomputable def ec74239_2838_1_64 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 1)) ec74239_2838_1_58

theorem ec74239_2838_1_111 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), @LE.le.{0} Real Real.instLE (@Nat.cast.{0} Real Real.instNatCast (@Nat.floor.{0} Real Real.semiring Real.partialOrder (@FloorRing.toFloorSemiring.{0} Real Real.instRing Real.linearOrder Real.instFloorRing) (ec74239_2838_1_108 P C))) (@Max.max.{0} Real Real.instMax (ec74239_2838_1_108 P C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_floor (ec74239_2838_1_108 P C)).1

theorem ec74239_2838_1_189 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec74239_2838_1_170 P) → @LE.le.{0} Real Real.instLE (ec74239_2838_1_38 P C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec74239_2838_1_170 P) (ec74239_2838_1_38 P C)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec74239_2838_1_170 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec74239_2838_1_38 P C) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec74239_2838_1_170 P) (ec74239_2838_1_38 P C)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec74239_2838_1_170 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (ec74239_2838_1_38 P C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec74239_2838_1_170 P) (ec74239_2838_1_38 P C))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec74239_2838_1_170 P) → @LE.le.{0} Real Real.instLE (ec74239_2838_1_170 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec74239_2838_1_170 P) (ec74239_2838_1_38 P C)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec74239_2838_1_38 P C) → @LE.le.{0} Real Real.instLE (ec74239_2838_1_38 P C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec74239_2838_1_170 P) (ec74239_2838_1_38 P C)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec74239_2838_1_170 P) (ec74239_2838_1_38 P C)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec74239_2838_1_170 P) (ec74239_2838_1_38 P C))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec74239_2838_1_170 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec74239_2838_1_38 P C)))) (@LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec74239_2838_1_170 P) (ec74239_2838_1_38 P C)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec74239_2838_1_170 P) (ec74239_2838_1_38 P C))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec74239_2838_1_170 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec74239_2838_1_38 P C))))))))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec74239_2838_1_170 P) (ec74239_2838_1_38 P C)).2.2.2.2.2

theorem ec74239_2838_1_191 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), And (@LE.le.{0} Real Real.instLE (ec74239_2838_1_170 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec74239_2838_1_38 P C) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec74239_2838_1_170 P) (ec74239_2838_1_38 P C)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec74239_2838_1_170 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (ec74239_2838_1_38 P C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec74239_2838_1_170 P) (ec74239_2838_1_38 P C))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec74239_2838_1_170 P) → @LE.le.{0} Real Real.instLE (ec74239_2838_1_170 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec74239_2838_1_170 P) (ec74239_2838_1_38 P C)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec74239_2838_1_38 P C) → @LE.le.{0} Real Real.instLE (ec74239_2838_1_38 P C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec74239_2838_1_170 P) (ec74239_2838_1_38 P C)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec74239_2838_1_170 P) (ec74239_2838_1_38 P C)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec74239_2838_1_170 P) (ec74239_2838_1_38 P C))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec74239_2838_1_170 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec74239_2838_1_38 P C)))) (@LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec74239_2838_1_170 P) (ec74239_2838_1_38 P C)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec74239_2838_1_170 P) (ec74239_2838_1_38 P C))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec74239_2838_1_170 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec74239_2838_1_38 P C)))))))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ (ec74239_2838_1_189 P C).2

theorem ec74239_2838_1_229 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec74239_2838_1_22 (ec74239_2838_1_219 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec74239_2838_1_22 (ec74239_2838_1_219 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec74239_2838_1_22 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 12) ec74239_2838_1_22 (ec74239_2838_1_219 P)

theorem ec74239_2838_1_231 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec74239_2838_1_22 (ec74239_2838_1_219 P) ec74239_2838_1_22 (ec74239_2838_1_219 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 12) ec74239_2838_1_22 (ec74239_2838_1_219 P)

theorem ec74239_2838_1_232 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec74239_2838_1_22 (ec74239_2838_1_219 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec74239_2838_1_22 (ec74239_2838_1_219 P)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec74239_2838_1_22 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 12) ec74239_2838_1_22 (ec74239_2838_1_219 P)

theorem ec74239_2838_1_315 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec74239_2838_1_22 (ec74239_2838_1_219 P) ec74239_2838_1_7 (ec74239_2838_1_118 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 12) ec74239_2838_1_22 (ec74239_2838_1_219 P) ec74239_2838_1_7 (ec74239_2838_1_147 P) (ec74239_2838_1_118 P) (ec74239_2838_1_231 P)

theorem ec74239_2838_1_650 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), @LE.le.{0} Real Real.instLE (@Nat.cast.{0} Real Real.instNatCast (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup.T P C)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@OfNat.ofNat.{0} Real (nat_lit 2) (@instOfNatAtLeastTwo.{0} Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (OAI.NumberTheory.ABC.Scale.gamma (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P))) (@Nat.cast.{0} Real Real.instNatCast (OAI.NumberTheory.ABC.Scale.n (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P)))) (@Nat.cast.{0} Real Real.instNatCast (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup.q P C))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2838_1_4 P C

theorem ec74239_2838_1_653 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), And (@LE.le.{0} Real Real.instLE (ec74239_2838_1_170 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec74239_2838_1_38 P C) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec74239_2838_1_170 P) (ec74239_2838_1_38 P C)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec74239_2838_1_170 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (ec74239_2838_1_38 P C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec74239_2838_1_170 P) (ec74239_2838_1_38 P C))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec74239_2838_1_170 P) → @LE.le.{0} Real Real.instLE (ec74239_2838_1_170 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec74239_2838_1_170 P) (ec74239_2838_1_38 P C)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec74239_2838_1_38 P C) → @LE.le.{0} Real Real.instLE (ec74239_2838_1_38 P C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec74239_2838_1_170 P) (ec74239_2838_1_38 P C)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec74239_2838_1_170 P) (ec74239_2838_1_38 P C)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec74239_2838_1_170 P) (ec74239_2838_1_38 P C))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec74239_2838_1_170 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec74239_2838_1_38 P C)))) (@LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec74239_2838_1_170 P) (ec74239_2838_1_38 P C)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec74239_2838_1_170 P) (ec74239_2838_1_38 P C))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec74239_2838_1_170 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec74239_2838_1_38 P C)))))))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2838_1_191 P C

theorem ec74239_2838_1_654 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), @LE.le.{0} Real Real.instLE (@Nat.cast.{0} Real Real.instNatCast (@Nat.floor.{0} Real Real.semiring Real.partialOrder (@FloorRing.toFloorSemiring.{0} Real Real.instRing Real.linearOrder Real.instFloorRing) (ec74239_2838_1_108 P C))) (@Max.max.{0} Real Real.instMax (ec74239_2838_1_108 P C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2838_1_111 P C

theorem ec74239_2838_1_657 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), Not (@LE.le.{0} Real Real.instLE (ec74239_2838_1_129 P C) (ec74239_2838_1_127 P C)) → @LT.lt.{0} Real Real.instLT (ec74239_2838_1_649 P C) (ec74239_2838_1_642 P C) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (h : Not (@LE.le.{0} Real Real.instLE (ec74239_2838_1_129 P C) (ec74239_2838_1_127 P C))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe (ec74239_2838_1_642 P C) (ec74239_2838_1_649 P C) h

end Setup

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end
end


