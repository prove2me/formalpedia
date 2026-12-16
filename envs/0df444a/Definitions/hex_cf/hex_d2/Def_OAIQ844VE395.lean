-- Prove2me | Definitions.hex_cf.hex_d2.Def_OAIQ844VE395
-- name    : OAIQ844VE395
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T21:59:22.979243+00:00
-- url     : https://prove2.me/theorems/cfd2236e-4313-57d8-a9fb-6aff9691f3aa
-- title:
--   Definitions bundle OAIQ844VE395 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 794 declarations of OpenAI's Lean: 691 definitions, 2 inductive types or structures and 101 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_4268_1_126`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_4268_1_128`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_4268_1_130`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_4268_1_131`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_4268_1_139`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_4268_1_140`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_4268_1_144`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_4268_1_147`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_4268_1_148`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_4268_1_152`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_4268_1_154`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_4268_1_159`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_4268_1_161`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_4268_1_162`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_4268_1_166`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_4268_1_172`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_4268_1_173`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_4268_1_175`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_4268_1_177`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_4268_1_178`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_4268_1_179`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_4268_1_183`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_4268_1_184`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_4268_1_185`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_4268_1_187`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_4268_1_191`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_4268_1_197`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_4268_1_198`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_4268_1_199`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_4268_1_201`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_4268_1_202`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_4268_1_208`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_4268_1_209`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_4268_1_210`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_4268_1_211`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_4268_1_231`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_4268_1_233`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_4268_1_235`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_4268_1_236`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_4268_1_241` and 653 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Jacobian_GluingCorrection`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/GluingCorrection.lean), [`EffectiveVojta_Obstruction_FoldableTransport`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/FoldableTransport.lean), [`EffectiveVojta_Obstruction_IdentityCongruences`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/IdentityCongruences.lean), [`EffectiveVojta_Obstruction_SmallMasks`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/SmallMasks.lean), [`EffectiveVojta_Obstruction_TransportFamilies`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/TransportFamilies.lean), [`EffectiveVojta_Obstruction_TransportPadding`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/TransportPadding.lean), [`EffectiveVojta_Obstruction_TransportParameters`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/TransportParameters.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE382`, `OAIQ844VE383`, `OAIQ844VE385` and `OAIQ844VE386` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE402`, `OAIQ844VE403`, `OAIQ844VE404`, `OAIQ844VE405` and `OAIQ844VE406`.
-- source:
--   OpenAI, Vojta's conjecture and strong Bombieri-Lang, OpenAI Math Release, December 11, 2026, https://github.com/openai/math (result family 383; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/NumberTheory at commit 0a7d702

import Lean
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Algebra.Group.Pointwise.Set.ListOfFn
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Division
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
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
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.List.Nodup
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Perfect
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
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
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.RingTheory.WittVector.Identities
import Mathlib.RingTheory.WittVector.Teichmuller
import Mathlib.RingTheory.WittVector.Truncated
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.GCongr
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_99.hex_b9.Def_OAIQ844VE382
import Definitions.hex_9f.hex_d1.Def_OAIQ844VE383
import Definitions.hex_41.hex_c4.Def_OAIQ844VE385
import Definitions.hex_7d.hex_d8.Def_OAIQ844VE386

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_GluingCorrection
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instModuleR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Correction of jet discrepancies

After digit substitution, split the discrepancy multipliers by the exponent
of the base slot. Adjust the coefficient at the threshold so that the
low-degree part vanishes at the target. Subtract that part times the
corresponding discrepancy factor. On jets the remainder has the full
prescribed factor by the splitting and the two-scale discrepancy identities.

The energy bounds are independent of the digit parameter `K`.
-/

noncomputable section
namespace OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing

open OAI.NumberTheory.ABC.Witt MvPolynomial Filter

variable {B K H : ℝ}

namespace Augmented

variable (a : Augmented B K H) {p : ℕ} [Fact p.Prime]

/-! ## Digit substitution -/

/-! ## Degree and energy bounds -/

variable (g : Scale B K H)
include g

section
variable {f : WP (Option a.ι) a.s (ZMod p)} (hf : Deg (wt p) (B * lastWeight p a.s) f)
include hf

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4268_1_126 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec73929_4268_1_125

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4268_1_128 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec73929_4268_1_125

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4268_1_130 :
    Nat :=
  ec73929_4268_1_128 (nat_lit 1)

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4268_1_131 :
    Nat :=
  ec73929_4268_1_126 (nat_lit 1)

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4268_1_139 :
    Nat :=
  ec73929_4268_1_128 ec73929_4268_1_9

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4268_1_140 :
    Nat :=
  ec73929_4268_1_126 ec73929_4268_1_9

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4268_1_144 :
    Nat :=
  ec73929_4268_1_128 ec73929_4268_1_28

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4268_1_147 :
    Nat :=
  Nat.add (nat_lit 0) ec73929_4268_1_139

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4268_1_148 :
    Nat :=
  ec73929_4268_1_126 ec73929_4268_1_28

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4268_1_152 :
    Nat :=
  ec73929_4268_1_126 ec73929_4268_1_43

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4268_1_154 :
    Nat :=
  ec73929_4268_1_128 ec73929_4268_1_43

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4268_1_159 :
    Nat :=
  ec73929_4268_1_7 ec73929_4268_1_147

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4268_1_161 :
    Nat :=
  ec73929_4268_1_128 ec73929_4268_1_57

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4268_1_162 :
    Nat :=
  Nat.add (nat_lit 0) ec73929_4268_1_154

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4268_1_166 :
    Nat :=
  ec73929_4268_1_126 ec73929_4268_1_57

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4268_1_172 :
    Nat :=
  Nat.mul (nat_lit 2) ec73929_4268_1_166

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4268_1_173 :
    Nat :=
  ec73929_4268_1_128 ec73929_4268_1_65

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4268_1_175 :
    Nat :=
  ec73929_4268_1_126 ec73929_4268_1_65

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4268_1_177 :
    Nat :=
  ec73929_4268_1_1 ec73929_4268_1_162

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4268_1_178 :
    Nat :=
  ec73929_4268_1_128 ec73929_4268_1_82

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4268_1_179 :
    Nat :=
  ec73929_4268_1_126 ec73929_4268_1_82

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4268_1_183 :
    Nat :=
  ec73929_4268_1_126 ec73929_4268_1_89

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4268_1_184 :
    Nat :=
  ec73929_4268_1_128 ec73929_4268_1_89

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4268_1_185 :
    Nat :=
  Nat.mul (nat_lit 594) ec73929_4268_1_179

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4268_1_187 :
    Nat :=
  ec73929_4268_1_126 ec73929_4268_1_96

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4268_1_191 :
    Nat :=
  ec73929_4268_1_128 ec73929_4268_1_96

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4268_1_197 :
    Nat :=
  ec73929_4268_1_128 ec73929_4268_1_106

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4268_1_198 :
    Nat :=
  ec73929_4268_1_126 ec73929_4268_1_106

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4268_1_199 :
    Nat :=
  Nat.mul (nat_lit 10) ec73929_4268_1_187

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4268_1_201 :
    Nat :=
  ec73929_4268_1_128 ec73929_4268_1_115

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4268_1_202 :
    Nat :=
  ec73929_4268_1_126 ec73929_4268_1_115

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4268_1_208 :
    Nat :=
  ec73929_4268_1_128 ec73929_4268_1_122

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4268_1_209 :
    Nat :=
  ec73929_4268_1_126 ec73929_4268_1_122

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4268_1_210 :
    Nat :=
  Nat.mul (nat_lit 256) ec73929_4268_1_201

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4268_1_211 :
    Nat :=
  Nat.mul (nat_lit 10) ec73929_4268_1_202

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4268_1_231 :
    Nat :=
  Nat.add ec73929_4268_1_131 ec73929_4268_1_161

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4268_1_233 :
    Nat :=
  ec73929_4268_1_1 ec73929_4268_1_231

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4268_1_235 :
    Nat :=
  Nat.add ec73929_4268_1_172 ec73929_4268_1_144

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4268_1_236 :
    Nat :=
  Nat.add ec73929_4268_1_140 ec73929_4268_1_178

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4268_1_241 :
    Nat :=
  ec73929_4268_1_7 ec73929_4268_1_236

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4268_1_242 :
    Nat :=
  ec73929_4268_1_1 ec73929_4268_1_235

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4268_1_244 :
    Nat :=
  Nat.add ec73929_4268_1_175 ec73929_4268_1_161

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4268_1_245 :
    Nat :=
  Nat.add ec73929_4268_1_159 ec73929_4268_1_177

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4268_1_248 :
    Nat :=
  ec73929_4268_1_1 ec73929_4268_1_244

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4268_1_249 :
    Nat :=
  Nat.add ec73929_4268_1_183 ec73929_4268_1_173

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4268_1_252 :
    Nat :=
  Nat.add ec73929_4268_1_209 ec73929_4268_1_148

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4268_1_254 :
    Nat :=
  ec73929_4268_1_1 ec73929_4268_1_249

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4268_1_255 :
    Nat :=
  Nat.add ec73929_4268_1_179 ec73929_4268_1_191

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4268_1_256 :
    Nat :=
  Nat.add ec73929_4268_1_152 ec73929_4268_1_208

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4268_1_259 :
    Nat :=
  ec73929_4268_1_1 ec73929_4268_1_256

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4268_1_260 :
    Nat :=
  ec73929_4268_1_4 ec73929_4268_1_255

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4268_1_266 :
    Nat :=
  Nat.add ec73929_4268_1_185 ec73929_4268_1_210

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4268_1_267 :
    Nat :=
  Nat.add ec73929_4268_1_199 ec73929_4268_1_198

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4268_1_271 :
    Nat :=
  ec73929_4268_1_2 ec73929_4268_1_266

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4268_1_272 :
    Nat :=
  Nat.add ec73929_4268_1_211 ec73929_4268_1_197

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4268_1_274 :
    Nat :=
  ec73929_4268_1_1 ec73929_4268_1_272

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4268_1_283 :
    Nat :=
  Nat.add ec73929_4268_1_252 ec73929_4268_1_130

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4268_1_286 :
    Nat :=
  ec73929_4268_1_1 ec73929_4268_1_283

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4268_1_290 :
    Nat :=
  Nat.add ec73929_4268_1_267 ec73929_4268_1_184

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4268_1_291 :
    Nat :=
  ec73929_4268_1_1 ec73929_4268_1_290

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4268_1_296 :
    Nat :=
  Nat.add ec73929_4268_1_242 ec73929_4268_1_254

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4268_1_298 :
    Nat :=
  Nat.add ec73929_4268_1_248 ec73929_4268_1_259

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4268_1_299 :
    Nat :=
  Nat.add ec73929_4268_1_271 ec73929_4268_1_245

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4268_1_301 :
    Nat :=
  Nat.add ec73929_4268_1_286 ec73929_4268_1_233

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4268_1_303 :
    Nat :=
  Nat.add ec73929_4268_1_260 ec73929_4268_1_274

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4268_1_319 :
    Nat :=
  Nat.add ec73929_4268_1_241 ec73929_4268_1_296

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4268_1_329 :
    Nat :=
  Nat.add ec73929_4268_1_291 ec73929_4268_1_303

omit hf g [Fact p.Prime] in
theorem ec73929_4268_1_331 :
    ∀ (B K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48848) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48848) ec73929_4268_1_125 (ec73929_4268_1_327 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48848) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 48848) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48848) ec73929_4268_1_125 (ec73929_4268_1_327 B K) d t :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 48848) ec73929_4268_1_125 (ec73929_4268_1_327 B K)

omit hf g [Fact p.Prime] in
theorem ec73929_4268_1_332 :
    ∀ (B K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48848) ec73929_4268_1_125 (ec73929_4268_1_327 B K) ec73929_4268_1_125 (ec73929_4268_1_327 B K) :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 48848) ec73929_4268_1_125 (ec73929_4268_1_327 B K)

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4268_1_333 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48848) ec73929_4268_1_125 (ec73929_4268_1_327 B K)

omit hf g [Fact p.Prime] in
theorem ec73929_4268_1_334 :
    ∀ (B K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48848) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48848) ec73929_4268_1_125 (ec73929_4268_1_327 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48848) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 48848) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48848) ec73929_4268_1_125 (ec73929_4268_1_327 B K)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec73929_4268_1_125 d) :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 48848) ec73929_4268_1_125 (ec73929_4268_1_327 B K)

omit hf g [Fact p.Prime] in
theorem ec73929_4268_1_335 :
    ∀ (B K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48848) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48848) ec73929_4268_1_125 (ec73929_4268_1_327 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48848) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 48848) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48848) ec73929_4268_1_125 (ec73929_4268_1_327 B K)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec73929_4268_1_125 d) :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 48848) ec73929_4268_1_125 (ec73929_4268_1_327 B K)

omit hf g [Fact p.Prime] in
theorem ec73929_4268_1_336 :
    ∀ (B K x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73929_4268_1_333 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73929_4268_1_333 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73929_4268_1_333 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k l) :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec73929_4268_1_333 B K)

omit hf g [Fact p.Prime] in
theorem ec73929_4268_1_337 :
    ∀ (B K x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73929_4268_1_333 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73929_4268_1_333 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec73929_4268_1_333 B K)

omit hf g [Fact p.Prime] in
theorem ec73929_4268_1_338 :
    ∀ (B K : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4268_1_333 B K) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4268_1_333 B K) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4268_1_333 B K) (Nat.add k l) (Bool.or s t) :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec73929_4268_1_333 B K)

omit hf g [Fact p.Prime] in
theorem ec73929_4268_1_339 :
    ∀ (B K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73929_4268_1_333 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec73929_4268_1_333 B K)

omit hf g [Fact p.Prime] in
theorem ec73929_4268_1_340 :
    ∀ (B K : Real) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4268_1_333 B K) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4268_1_333 B K) (Nat.mul (Nat.succ n) k) s :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec73929_4268_1_333 B K)

omit hf g [Fact p.Prime] in
theorem ec73929_4268_1_341 :
    ∀ (B K x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73929_4268_1_333 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73929_4268_1_333 B K) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4268_1_333 B K) (Nat.add k l) Bool.false :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec73929_4268_1_333 B K)

omit hf g [Fact p.Prime] in
theorem ec73929_4268_1_342 :
    ∀ (B K x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73929_4268_1_333 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73929_4268_1_333 B K) y l → @Eq.{1} Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4268_1_333 B K) (Nat.add k l) Bool.false :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec73929_4268_1_333 B K)

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4268_1_343 :
    Nat :=
  Nat.add ec73929_4268_1_298 ec73929_4268_1_301

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4268_1_346 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48848) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48848) ec73929_4268_1_125) :=
  fun (B K : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 48848) ec73929_4268_1_125 ec73929_4268_1_17 (ec73929_4268_1_344 B K)

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4268_1_347 :
    Nat :=
  Nat.add ec73929_4268_1_299 ec73929_4268_1_319

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4268_1_365 :
    Nat :=
  Nat.add ec73929_4268_1_329 ec73929_4268_1_343

omit hf g [Fact p.Prime] in
theorem ec73929_4268_1_368 :
    ∀ (B K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48848) ec73929_4268_1_125 (ec73929_4268_1_327 B K) ec73929_4268_1_122 (ec73929_4268_1_325 B K) :=
  fun (B K : Real) ↦ ec73929_4268_1_331 B K ec73929_4268_1_122 (ec73929_4268_1_15 K) (ec73929_4268_1_325 B K) (ec73929_4268_1_332 B K)

omit hf g [Fact p.Prime] in
theorem ec73929_4268_1_372 :
    @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec73929_4268_1_168 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 40000000004) ec73929_4268_1_31 ec73929_4268_1_217 (Nat.add ec73929_4268_1_72 ec73929_4268_1_101) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec73929_4268_1_168 (nat_lit 0) (ec73929_4268_1_37 ec73929_4268_1_6) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec73929_4268_1_228) (ec73929_4268_1_226 ec73929_4268_1_6 ec73929_4268_1_168 ec73929_4268_1_67 ec73929_4268_1_227) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec73929_4268_1_228 ec73929_4268_1_72 ec73929_4268_1_101 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec73929_4268_1_228 ec73929_4268_1_52 Bool.true (nat_lit 9999999999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec73929_4268_1_228 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec73929_4268_1_35 (nat_lit 0) ec73929_4268_1_44 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec73929_4268_1_228) (ec73929_4268_1_229 (nat_lit 1) ec73929_4268_1_35 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004)) ec73929_4268_1_300) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec73929_4268_1_228 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000000000) ec73929_4268_1_35) ec73929_4268_1_168 ec73929_4268_1_51 ec73929_4268_1_53 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec73929_4268_1_228 ec73929_4268_1_35 ec73929_4268_1_47 (nat_lit 10000000000) (ec73929_4268_1_226 (nat_lit 1) ec73929_4268_1_35 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004)) ec73929_4268_1_300)) (ec73929_4268_1_229 ec73929_4268_1_6 ec73929_4268_1_168 ec73929_4268_1_67 ec73929_4268_1_227) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec73929_4268_1_168 ec73929_4268_1_35 Bool.false (nat_lit 10000000000) (nat_lit 0) ec73929_4268_1_142)))

omit hf g [Fact p.Prime] in
theorem ec73929_4268_1_373 :
    ∀ (B K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48848) ec73929_4268_1_125 (ec73929_4268_1_327 B K) ec73929_4268_1_115 (ec73929_4268_1_322 B K) :=
  fun (B K : Real) ↦ ec73929_4268_1_331 B K ec73929_4268_1_115 ec73929_4268_1_17 (ec73929_4268_1_322 B K) (ec73929_4268_1_368 B K)

omit hf g [Fact p.Prime] in
theorem ec73929_4268_1_374 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero B :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec73929_4268_1_168 B ec73929_4268_1_372 (ec73929_4268_1_22 B K H g)

omit hf g [Fact p.Prime] in
theorem ec73929_4268_1_375 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true ec73929_4268_1_168) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true B) :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.true ec73929_4268_1_168 B (ec73929_4268_1_22 B K H g) ec73929_4268_1_372

omit hf g [Fact p.Prime] in
theorem ec73929_4268_1_376 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec73929_4268_1_97 B) K) :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ (ec73929_4268_1_112 B K).1 ((ec73929_4268_1_69 B).1 (ec73929_4268_1_374 B K H g)) (ec73929_4268_1_85 B K H g)

omit hf g [Fact p.Prime] in
theorem ec73929_4268_1_377 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) K (ec73929_4268_1_98 B)) :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ (ec73929_4268_1_110 B K).1 (ec73929_4268_1_85 B K H g) ((ec73929_4268_1_68 B).1 (ec73929_4268_1_374 B K H g))

omit hf g [Fact p.Prime] in
theorem ec73929_4268_1_378 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) K (ec73929_4268_1_98 B))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true K) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec73929_4268_1_98 B))) :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ (ec73929_4268_1_110 B K).2.2.2.2.2.2.2.2.2.2.1 (ec73929_4268_1_377 B K H g)

omit hf g [Fact p.Prime] in
theorem ec73929_4268_1_380 :
    ∀ (B K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48848) ec73929_4268_1_125 (ec73929_4268_1_327 B K) ec73929_4268_1_106 (ec73929_4268_1_321 B K) :=
  fun (B K : Real) ↦ ec73929_4268_1_331 B K ec73929_4268_1_106 ec73929_4268_1_16 (ec73929_4268_1_321 B K) (ec73929_4268_1_373 B K)

omit hf g [Fact p.Prime] in
theorem ec73929_4268_1_382 :
    ∀ (B K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48848) ec73929_4268_1_125 (ec73929_4268_1_327 B K) ec73929_4268_1_96 (ec73929_4268_1_317 B K) :=
  fun (B K : Real) ↦ ec73929_4268_1_331 B K ec73929_4268_1_96 ec73929_4268_1_18 (ec73929_4268_1_317 B K) (ec73929_4268_1_380 B K)

omit hf g [Fact p.Prime] in
theorem ec73929_4268_1_383 :
    ∀ (B K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48848) ec73929_4268_1_125 (ec73929_4268_1_327 B K) ec73929_4268_1_89 (ec73929_4268_1_305 B K) :=
  fun (B K : Real) ↦ ec73929_4268_1_331 B K ec73929_4268_1_89 ec73929_4268_1_19 (ec73929_4268_1_305 B K) (ec73929_4268_1_382 B K)

omit hf g [Fact p.Prime] in
theorem ec73929_4268_1_385 :
    ∀ (B K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48848) ec73929_4268_1_125 (ec73929_4268_1_327 B K) ec73929_4268_1_82 (ec73929_4268_1_294 B K) :=
  fun (B K : Real) ↦ ec73929_4268_1_331 B K ec73929_4268_1_82 ec73929_4268_1_111 (ec73929_4268_1_294 B K) (ec73929_4268_1_383 B K)

omit hf g [Fact p.Prime] in
theorem ec73929_4268_1_388 :
    ∀ (B K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48848) ec73929_4268_1_125 (ec73929_4268_1_327 B K) ec73929_4268_1_65 (ec73929_4268_1_278 B K) :=
  fun (B K : Real) ↦ ec73929_4268_1_331 B K ec73929_4268_1_65 ec73929_4268_1_176 (ec73929_4268_1_278 B K) (ec73929_4268_1_385 B K)

omit hf g [Fact p.Prime] in
theorem ec73929_4268_1_392 :
    ∀ (B K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48848) ec73929_4268_1_125 (ec73929_4268_1_327 B K) ec73929_4268_1_57 (ec73929_4268_1_262 B K) :=
  fun (B K : Real) ↦ ec73929_4268_1_331 B K ec73929_4268_1_57 (ec73929_4268_1_12 B) (ec73929_4268_1_262 B K) (ec73929_4268_1_388 B K)

omit hf g [Fact p.Prime] in
theorem ec73929_4268_1_393 :
    ∀ (B K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48848) ec73929_4268_1_125 (ec73929_4268_1_327 B K) ec73929_4268_1_43 (ec73929_4268_1_239 B K) :=
  fun (B K : Real) ↦ ec73929_4268_1_331 B K ec73929_4268_1_43 ec73929_4268_1_49 (ec73929_4268_1_239 B K) (ec73929_4268_1_392 B K)

omit hf g [Fact p.Prime] in
theorem ec73929_4268_1_395 :
    ∀ (B K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48848) ec73929_4268_1_125 (ec73929_4268_1_327 B K) ec73929_4268_1_28 (ec73929_4268_1_192 B K) :=
  fun (B K : Real) ↦ ec73929_4268_1_331 B K ec73929_4268_1_28 (ec73929_4268_1_108 B) (ec73929_4268_1_192 B K) (ec73929_4268_1_393 B K)

omit hf g [Fact p.Prime] in
theorem ec73929_4268_1_397 :
    ∀ (B K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48848) ec73929_4268_1_125 (ec73929_4268_1_327 B K) ec73929_4268_1_9 (ec73929_4268_1_151 B K) :=
  fun (B K : Real) ↦ ec73929_4268_1_331 B K ec73929_4268_1_9 ec73929_4268_1_35 (ec73929_4268_1_151 B K) (ec73929_4268_1_395 B K)

omit hf g [Fact p.Prime] in
theorem ec73929_4268_1_405 :
    ∀ (B K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4268_1_333 B K) (Nat.mul (Nat.succ (nat_lit 127)) ec73929_4268_1_290) Bool.false :=
  fun (B K : Real) ↦ ec73929_4268_1_340 B K ec73929_4268_1_290 Bool.false (nat_lit 127) (ec73929_4268_1_342 B K ec73929_4268_1_63 ec73929_4268_1_19 ec73929_4268_1_267 ec73929_4268_1_184 (ec73929_4268_1_336 B K ec73929_4268_1_39 ec73929_4268_1_16 ec73929_4268_1_199 ec73929_4268_1_198 (ec73929_4268_1_337 B K ec73929_4268_1_18 ec73929_4268_1_187 (nat_lit 10) (ec73929_4268_1_334 B K ec73929_4268_1_96 ec73929_4268_1_18 (ec73929_4268_1_317 B K) (ec73929_4268_1_380 B K))) (ec73929_4268_1_334 B K ec73929_4268_1_106 ec73929_4268_1_16 (ec73929_4268_1_321 B K) (ec73929_4268_1_373 B K))) (ec73929_4268_1_335 B K ec73929_4268_1_89 ec73929_4268_1_19 (ec73929_4268_1_305 B K) (ec73929_4268_1_382 B K)) ec73929_4268_1_74)

omit hf g [Fact p.Prime] in
theorem ec73929_4268_1_407 :
    ∀ (B K : Real), @Eq.{1} Real ec73929_4268_1_111 ec73929_4268_1_35 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4268_1_333 B K) (Nat.add ec73929_4268_1_140 ec73929_4268_1_178) Bool.false :=
  fun (B K : Real) ↦ ec73929_4268_1_342 B K ec73929_4268_1_35 ec73929_4268_1_111 ec73929_4268_1_140 ec73929_4268_1_178 (ec73929_4268_1_334 B K ec73929_4268_1_9 ec73929_4268_1_35 (ec73929_4268_1_151 B K) (ec73929_4268_1_395 B K)) (ec73929_4268_1_335 B K ec73929_4268_1_82 ec73929_4268_1_111 (ec73929_4268_1_294 B K) (ec73929_4268_1_383 B K))

omit hf g [Fact p.Prime] in
theorem ec73929_4268_1_408 :
    ∀ (B K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4268_1_333 B K) (Nat.add ec73929_4268_1_140 ec73929_4268_1_178) Bool.false :=
  fun (B K : Real) ↦ ec73929_4268_1_407 B K ec73929_4268_1_150

omit hf g [Fact p.Prime] in
theorem ec73929_4268_1_411 :
    ∀ (B K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4268_1_333 B K) (Nat.mul (Nat.succ (nat_lit 4249)) ec73929_4268_1_236) Bool.false :=
  fun (B K : Real) ↦ ec73929_4268_1_340 B K ec73929_4268_1_236 Bool.false (nat_lit 4249) (ec73929_4268_1_408 B K)

omit hf g [Fact p.Prime] in
theorem ec73929_4268_1_412 :
    ∀ (B K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4268_1_333 B K) ec73929_4268_1_303 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4268_1_333 B K) (Nat.add ec73929_4268_1_291 ec73929_4268_1_303) (Bool.or Bool.false Bool.false) :=
  fun (B K : Real) ↦ ec73929_4268_1_338 B K ec73929_4268_1_291 ec73929_4268_1_303 Bool.false Bool.false (ec73929_4268_1_405 B K)

omit hf g [Fact p.Prime] in
theorem ec73929_4268_1_421 :
    ∀ (B K : Real), @Eq.{1} Real (ec73929_4268_1_108 B) (ec73929_4268_1_33 B) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4268_1_333 B K) (Nat.add ec73929_4268_1_172 ec73929_4268_1_144) Bool.false :=
  fun (B K : Real) ↦ ec73929_4268_1_342 B K (ec73929_4268_1_33 B) (ec73929_4268_1_108 B) ec73929_4268_1_172 ec73929_4268_1_144 (ec73929_4268_1_337 B K (ec73929_4268_1_12 B) ec73929_4268_1_166 (nat_lit 2) (ec73929_4268_1_334 B K ec73929_4268_1_57 (ec73929_4268_1_12 B) (ec73929_4268_1_262 B K) (ec73929_4268_1_388 B K))) (ec73929_4268_1_335 B K ec73929_4268_1_28 (ec73929_4268_1_108 B) (ec73929_4268_1_192 B K) (ec73929_4268_1_393 B K))

omit hf g [Fact p.Prime] in
theorem ec73929_4268_1_422 :
    ∀ (B K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4268_1_333 B K) (Nat.add ec73929_4268_1_172 ec73929_4268_1_144) Bool.false :=
  fun (B K : Real) ↦ ec73929_4268_1_421 B K (ec73929_4268_1_77 B)

omit hf g [Fact p.Prime] in
theorem ec73929_4268_1_423 :
    ∀ (B K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4268_1_333 B K) ec73929_4268_1_296 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4268_1_333 B K) (Nat.add ec73929_4268_1_241 ec73929_4268_1_296) (Bool.or Bool.false Bool.false) :=
  fun (B K : Real) ↦ ec73929_4268_1_338 B K ec73929_4268_1_241 ec73929_4268_1_296 Bool.false Bool.false (ec73929_4268_1_411 B K)

omit hf g [Fact p.Prime] in
theorem ec73929_4268_1_430 :
    ∀ (B K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4268_1_333 B K) (Nat.mul (Nat.succ (nat_lit 127)) ec73929_4268_1_235) Bool.false :=
  fun (B K : Real) ↦ ec73929_4268_1_340 B K ec73929_4268_1_235 Bool.false (nat_lit 127) (ec73929_4268_1_422 B K)

omit hf g [Fact p.Prime] in
theorem ec73929_4268_1_436 :
    ∀ (B K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4268_1_333 B K) ec73929_4268_1_254 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4268_1_333 B K) (Nat.add ec73929_4268_1_242 ec73929_4268_1_254) (Bool.or Bool.false Bool.false) :=
  fun (B K : Real) ↦ ec73929_4268_1_338 B K ec73929_4268_1_242 ec73929_4268_1_254 Bool.false Bool.false (ec73929_4268_1_430 B K)

omit hf g [Fact p.Prime] in
theorem ec73929_4268_1_443 :
    ∀ (B K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4268_1_333 B K) (Nat.add ec73929_4268_1_159 ec73929_4268_1_177) (Bool.or Bool.true Bool.false) :=
  fun (B K : Real) ↦ ec73929_4268_1_338 B K ec73929_4268_1_159 ec73929_4268_1_177 Bool.true Bool.false (ec73929_4268_1_340 B K ec73929_4268_1_147 Bool.true (nat_lit 4249) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec73929_4268_1_333 B K) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec73929_4268_1_35 (nat_lit 0) ec73929_4268_1_139 (ec73929_4268_1_339 B K) (ec73929_4268_1_335 B K ec73929_4268_1_9 ec73929_4268_1_35 (ec73929_4268_1_151 B K) (ec73929_4268_1_395 B K)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (ec73929_4268_1_340 B K ec73929_4268_1_162 Bool.false (nat_lit 127) (ec73929_4268_1_342 B K OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec73929_4268_1_49 (nat_lit 0) ec73929_4268_1_154 (ec73929_4268_1_339 B K) (ec73929_4268_1_335 B K ec73929_4268_1_43 ec73929_4268_1_49 (ec73929_4268_1_239 B K) (ec73929_4268_1_392 B K)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule Bool.true)))

omit hf g [Fact p.Prime] in
theorem ec73929_4268_1_444 :
    ∀ (B K : Real), @Eq.{1} Real (ec73929_4268_1_136 B K) (ec73929_4268_1_123 B K) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4268_1_333 B K) (Nat.add ec73929_4268_1_252 ec73929_4268_1_130) Bool.false :=
  fun (B K : Real) ↦ ec73929_4268_1_342 B K (ec73929_4268_1_123 B K) (ec73929_4268_1_136 B K) ec73929_4268_1_252 ec73929_4268_1_130 (ec73929_4268_1_336 B K (ec73929_4268_1_15 K) (ec73929_4268_1_108 B) ec73929_4268_1_209 ec73929_4268_1_148 (ec73929_4268_1_334 B K ec73929_4268_1_122 (ec73929_4268_1_15 K) (ec73929_4268_1_325 B K) (ec73929_4268_1_332 B K)) (ec73929_4268_1_334 B K ec73929_4268_1_28 (ec73929_4268_1_108 B) (ec73929_4268_1_192 B K) (ec73929_4268_1_393 B K))) (ec73929_4268_1_335 B K (nat_lit 1) (ec73929_4268_1_136 B K) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 48848)) (ec73929_4268_1_397 B K))

omit hf g [Fact p.Prime] in
theorem ec73929_4268_1_447 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4268_1_333 B K) (Nat.add ec73929_4268_1_252 ec73929_4268_1_130) Bool.false :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ ec73929_4268_1_444 B K (ec73929_4268_1_378 B K H g)

omit hf g [Fact p.Prime] in
theorem ec73929_4268_1_448 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4268_1_333 B K) (Nat.mul (Nat.succ (nat_lit 127)) ec73929_4268_1_283) Bool.false :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ ec73929_4268_1_340 B K ec73929_4268_1_283 Bool.false (nat_lit 127) (ec73929_4268_1_447 B K H g)

omit hf g [Fact p.Prime] in
theorem ec73929_4268_1_452 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4268_1_333 B K) ec73929_4268_1_233 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4268_1_333 B K) (Nat.add ec73929_4268_1_286 ec73929_4268_1_233) (Bool.or Bool.false Bool.false) :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ ec73929_4268_1_338 B K ec73929_4268_1_286 ec73929_4268_1_233 Bool.false Bool.false (ec73929_4268_1_448 B K H g)

omit hf g [Fact p.Prime] in
theorem ec73929_4268_1_460 :
    ∀ (B K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4268_1_333 B K) (Nat.add ec73929_4268_1_242 ec73929_4268_1_254) (Bool.or Bool.false Bool.false) :=
  fun (B K : Real) ↦ ec73929_4268_1_436 B K (ec73929_4268_1_340 B K ec73929_4268_1_249 Bool.false (nat_lit 127) (ec73929_4268_1_342 B K ec73929_4268_1_19 ec73929_4268_1_176 ec73929_4268_1_183 ec73929_4268_1_173 (ec73929_4268_1_334 B K ec73929_4268_1_89 ec73929_4268_1_19 (ec73929_4268_1_305 B K) (ec73929_4268_1_382 B K)) (ec73929_4268_1_335 B K ec73929_4268_1_65 ec73929_4268_1_176 (ec73929_4268_1_278 B K) (ec73929_4268_1_385 B K)) ec73929_4268_1_238))

omit hf g [Fact p.Prime] in
theorem ec73929_4268_1_476 :
    ∀ (B K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4268_1_333 B K) (Nat.add ec73929_4268_1_241 ec73929_4268_1_296) (Bool.or Bool.false Bool.false) :=
  fun (B K : Real) ↦ ec73929_4268_1_423 B K (ec73929_4268_1_460 B K)

-- The degree away from the base has a smaller bound.
omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4665_1_0 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) (nat_lit 1)

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4665_1_2 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4665_1_4 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 46800) (nat_lit 1)

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4665_1_14 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) ec73929_4665_1_0

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4665_1_17 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec73929_4665_1_2

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4665_1_18 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 46800) ec73929_4665_1_4

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4665_1_21 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec73929_4665_1_14

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4665_1_22 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec73929_4665_1_17

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4665_1_23 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec73929_4665_1_14

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4665_1_24 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec73929_4665_1_17

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4665_1_29 :
    Nat :=
  ec73929_4665_1_21 (nat_lit 1)

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4665_1_30 :
    Nat :=
  ec73929_4665_1_24 (nat_lit 1)

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4665_1_32 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 46800) ec73929_4665_1_18

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4665_1_33 :
    Nat :=
  ec73929_4665_1_23 (nat_lit 1)

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4665_1_34 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 46800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 46800) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 46800) (nat_lit 1) ec73929_4665_1_10 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 46800))

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4665_1_35 :
    Nat :=
  Nat.add (nat_lit 0) ec73929_4665_1_29

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4665_1_36 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 46800) ec73929_4665_1_32

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4665_1_37 :
    Nat :=
  ec73929_4665_1_22 ec73929_4665_1_2

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4665_1_38 :
    Nat :=
  Nat.mul (nat_lit 2) ec73929_4665_1_30

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4665_1_39 :
    Nat :=
  ec73929_4665_1_24 ec73929_4665_1_2

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4665_1_40 :
    Nat :=
  ec73929_4665_1_21 ec73929_4665_1_0

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4665_1_41 :
    Nat :=
  Nat.mul (nat_lit 10000000000) ec73929_4665_1_33

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4665_1_45 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 46800) ec73929_4665_1_36

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4665_1_46 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) (nat_lit 1) ec73929_4665_1_25 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004))

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4665_1_47 :
    Nat :=
  Nat.add (nat_lit 0) ec73929_4665_1_39

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4665_1_50 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 9999999999)) ec73929_4665_1_35

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4665_1_52 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 46800) ec73929_4665_1_45

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4665_1_53 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 46800) ec73929_4665_1_52

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4665_1_54 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 46800) ec73929_4665_1_53

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4665_1_57 :
    Nat :=
  Nat.add ec73929_4665_1_41 ec73929_4665_1_40

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4665_1_58 :
    Nat :=
  Nat.add ec73929_4665_1_37 ec73929_4665_1_38

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4665_1_60 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 46800) ec73929_4665_1_54

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4665_1_63 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 46800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 46800) ec73929_4665_1_4) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 46800) ec73929_4665_1_4 ec73929_4665_1_25 ec73929_4665_1_34

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4665_1_64 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 46800) ec73929_4665_1_60

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4665_1_68 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 46800) ec73929_4665_1_64

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4665_1_70 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec73929_4665_1_68

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4665_1_71 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec73929_4665_1_68

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4665_1_72 :
    Nat :=
  ec73929_4665_1_70 (nat_lit 1)

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4665_1_73 :
    Nat :=
  ec73929_4665_1_71 (nat_lit 1)

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4665_1_74 :
    Nat :=
  Nat.mul (nat_lit 256) ec73929_4665_1_73

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4665_1_75 :
    Nat :=
  Nat.mul (nat_lit 10) ec73929_4665_1_72

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4665_1_76 :
    Nat :=
  ec73929_4665_1_70 ec73929_4665_1_4

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4665_1_77 :
    Nat :=
  ec73929_4665_1_71 ec73929_4665_1_4

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4665_1_78 :
    Nat :=
  ec73929_4665_1_70 ec73929_4665_1_18

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4665_1_79 :
    Nat :=
  Nat.add (nat_lit 0) ec73929_4665_1_77

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4665_1_81 :
    Nat :=
  ec73929_4665_1_71 ec73929_4665_1_18

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4665_1_82 :
    Nat :=
  ec73929_4665_1_71 ec73929_4665_1_32

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4665_1_83 :
    Nat :=
  Nat.mul (nat_lit 594) ec73929_4665_1_78

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4665_1_84 :
    Nat :=
  ec73929_4665_1_70 ec73929_4665_1_32

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4665_1_86 :
    Nat :=
  ec73929_4665_1_8 ec73929_4665_1_79

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4665_1_87 :
    Nat :=
  ec73929_4665_1_70 ec73929_4665_1_36

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4665_1_88 :
    Nat :=
  ec73929_4665_1_71 ec73929_4665_1_36

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4665_1_89 :
    Nat :=
  ec73929_4665_1_71 ec73929_4665_1_45

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4665_1_90 :
    Nat :=
  ec73929_4665_1_70 ec73929_4665_1_45

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4665_1_91 :
    Nat :=
  Nat.mul (nat_lit 3) ec73929_4665_1_87

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4665_1_93 :
    Nat :=
  ec73929_4665_1_70 ec73929_4665_1_52

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4665_1_94 :
    Nat :=
  ec73929_4665_1_71 ec73929_4665_1_52

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4665_1_96 :
    Nat :=
  ec73929_4665_1_70 ec73929_4665_1_53

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4665_1_97 :
    Nat :=
  ec73929_4665_1_71 ec73929_4665_1_53

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4665_1_98 :
    Nat :=
  ec73929_4665_1_70 ec73929_4665_1_54

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4665_1_99 :
    Nat :=
  ec73929_4665_1_71 ec73929_4665_1_54

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4665_1_101 :
    Nat :=
  ec73929_4665_1_70 ec73929_4665_1_60

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4665_1_102 :
    Nat :=
  ec73929_4665_1_71 ec73929_4665_1_60

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4665_1_103 :
    Nat :=
  ec73929_4665_1_71 ec73929_4665_1_64

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4665_1_104 :
    Nat :=
  ec73929_4665_1_70 ec73929_4665_1_64

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4665_1_105 :
    Nat :=
  Nat.mul (nat_lit 10) ec73929_4665_1_101

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4665_1_108 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 46800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 46800) ec73929_4665_1_18) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 46800) ec73929_4665_1_18 ec73929_4665_1_65 ec73929_4665_1_63

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4665_1_110 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) ec73929_4665_1_0) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) ec73929_4665_1_0 ec73929_4665_1_92 ec73929_4665_1_46

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4665_1_111 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  fun (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (nat_lit 1) (ec73929_4665_1_107 B) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4665_1_113 :
    Nat :=
  Nat.add ec73929_4665_1_76 ec73929_4665_1_81

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4665_1_114 :
    Nat :=
  Nat.add ec73929_4665_1_83 ec73929_4665_1_74

omit hf g [Fact p.Prime] in
theorem ec73929_4665_1_116 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec73929_4665_1_14 ec73929_4665_1_110 ec73929_4665_1_14 ec73929_4665_1_110 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 40000000004) ec73929_4665_1_14 ec73929_4665_1_110

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4665_1_119 :
    Nat :=
  ec73929_4665_1_8 ec73929_4665_1_113

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4665_1_121 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 4)) ec73929_4665_1_114

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4665_1_123 :
    Nat :=
  Nat.add ec73929_4665_1_91 ec73929_4665_1_82

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4665_1_125 :
    Nat :=
  Nat.add ec73929_4665_1_90 ec73929_4665_1_88

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4665_1_126 :
    Nat :=
  ec73929_4665_1_1 ec73929_4665_1_123

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4665_1_127 :
    Nat :=
  Nat.add ec73929_4665_1_93 ec73929_4665_1_88

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4665_1_128 :
    Nat :=
  ec73929_4665_1_7 ec73929_4665_1_125

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4665_1_129 :
    Nat :=
  Nat.add ec73929_4665_1_75 ec73929_4665_1_103

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4665_1_130 :
    Nat :=
  Nat.add ec73929_4665_1_78 ec73929_4665_1_102

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4665_1_131 :
    Nat :=
  Nat.add ec73929_4665_1_84 ec73929_4665_1_98

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4665_1_132 :
    Nat :=
  ec73929_4665_1_1 ec73929_4665_1_127

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4665_1_133 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec73929_4665_1_2) :=
  fun (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) ec73929_4665_1_2 (ec73929_4665_1_55 B) (ec73929_4665_1_111 B)

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4665_1_134 :
    Nat :=
  Nat.add ec73929_4665_1_96 ec73929_4665_1_89

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4665_1_135 :
    Nat :=
  ec73929_4665_1_7 ec73929_4665_1_129

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4665_1_136 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 1215)) ec73929_4665_1_130

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4665_1_137 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 46800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 46800) ec73929_4665_1_32) :=
  fun (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 46800) ec73929_4665_1_32 (ec73929_4665_1_62 B) ec73929_4665_1_108

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4665_1_138 :
    Nat :=
  ec73929_4665_1_7 ec73929_4665_1_134

omit hf g [Fact p.Prime] in
theorem ec73929_4665_1_140 :
    ∀ (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec73929_4665_1_17 (ec73929_4665_1_133 B) ec73929_4665_1_17 (ec73929_4665_1_133 B) :=
  fun (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 12) ec73929_4665_1_17 (ec73929_4665_1_133 B)

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4665_1_143 :
    Nat :=
  Nat.add ec73929_4665_1_102 ec73929_4665_1_99

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4665_1_144 :
    Nat :=
  ec73929_4665_1_1 ec73929_4665_1_143

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4665_1_146 :
    Nat :=
  Nat.add ec73929_4665_1_105 ec73929_4665_1_104

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4665_1_147 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 46800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 46800) ec73929_4665_1_36) :=
  fun (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 46800) ec73929_4665_1_36 (ec73929_4665_1_6 B) (ec73929_4665_1_137 B)

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4665_1_148 :
    Nat :=
  Nat.add ec73929_4665_1_86 ec73929_4665_1_119

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4665_1_149 :
    Nat :=
  Nat.add ec73929_4665_1_131 ec73929_4665_1_94

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4665_1_150 :
    Nat :=
  ec73929_4665_1_1 ec73929_4665_1_149

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4665_1_151 :
    Nat :=
  Nat.add ec73929_4665_1_146 ec73929_4665_1_97

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4665_1_152 :
    Nat :=
  ec73929_4665_1_7 ec73929_4665_1_151

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4665_1_154 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 46800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 46800) ec73929_4665_1_45) :=
  fun (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 46800) ec73929_4665_1_45 ec73929_4665_1_95 (ec73929_4665_1_147 B)

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4665_1_155 :
    Nat :=
  Nat.add ec73929_4665_1_136 ec73929_4665_1_135

omit hf g [Fact p.Prime] in
theorem ec73929_4665_1_156 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec73929_4665_1_14 ec73929_4665_1_110 ec73929_4665_1_0 ec73929_4665_1_46 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 40000000004) ec73929_4665_1_14 ec73929_4665_1_110 ec73929_4665_1_0 ec73929_4665_1_92 ec73929_4665_1_46 ec73929_4665_1_116

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4665_1_157 :
    Nat :=
  Nat.add ec73929_4665_1_132 ec73929_4665_1_148

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4665_1_158 :
    Nat :=
  Nat.add ec73929_4665_1_128 ec73929_4665_1_150

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4665_1_159 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 46800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 46800) ec73929_4665_1_52) :=
  fun (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 46800) ec73929_4665_1_52 (ec73929_4665_1_109 B) (ec73929_4665_1_154 B)

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4665_1_160 :
    Nat :=
  Nat.add ec73929_4665_1_138 ec73929_4665_1_152

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4665_1_161 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 46800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 46800) ec73929_4665_1_53) :=
  fun (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 46800) ec73929_4665_1_53 ec73929_4665_1_12 (ec73929_4665_1_159 B)

omit hf g [Fact p.Prime] in
theorem ec73929_4665_1_162 :
    ∀ (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec73929_4665_1_17 (ec73929_4665_1_133 B) ec73929_4665_1_2 (ec73929_4665_1_111 B) :=
  fun (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 12) ec73929_4665_1_17 (ec73929_4665_1_133 B) ec73929_4665_1_2 (ec73929_4665_1_55 B) (ec73929_4665_1_111 B) (ec73929_4665_1_140 B)

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4665_1_163 :
    Nat :=
  Nat.add ec73929_4665_1_144 ec73929_4665_1_155

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4665_1_164 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 46800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 46800) ec73929_4665_1_54) :=
  fun (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 46800) ec73929_4665_1_54 ec73929_4665_1_13 (ec73929_4665_1_161 B)

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4665_1_165 :
    Nat :=
  Nat.add ec73929_4665_1_121 ec73929_4665_1_158

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4665_1_166 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 46800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 46800) ec73929_4665_1_60) :=
  fun (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 46800) ec73929_4665_1_60 ec73929_4665_1_9 (ec73929_4665_1_164 B)

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4665_1_167 :
    Nat :=
  Nat.add ec73929_4665_1_126 ec73929_4665_1_160

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4665_1_168 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 46800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 46800) ec73929_4665_1_64) :=
  fun (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 46800) ec73929_4665_1_64 ec73929_4665_1_11 (ec73929_4665_1_166 B)

omit hf g [Fact p.Prime] in
theorem ec73929_4665_1_170 :
    ∀ (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 46800) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 46800) ec73929_4665_1_68 (ec73929_4665_1_168 B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 46800) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 46800) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 46800) ec73929_4665_1_68 (ec73929_4665_1_168 B) d t :=
  fun (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 46800) ec73929_4665_1_68 (ec73929_4665_1_168 B)

omit hf g [Fact p.Prime] in
theorem ec73929_4665_1_171 :
    ∀ (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 46800) ec73929_4665_1_68 (ec73929_4665_1_168 B) ec73929_4665_1_68 (ec73929_4665_1_168 B) :=
  fun (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 46800) ec73929_4665_1_68 (ec73929_4665_1_168 B)

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4665_1_181 :
    Nat :=
  Nat.add ec73929_4665_1_157 ec73929_4665_1_167

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4665_1_182 :
    Nat :=
  Nat.add ec73929_4665_1_163 ec73929_4665_1_165

omit hf g [Fact p.Prime] in
theorem ec73929_4665_1_183 :
    ∀ (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 46800) ec73929_4665_1_68 (ec73929_4665_1_168 B) ec73929_4665_1_64 (ec73929_4665_1_166 B) :=
  fun (B : Real) ↦ ec73929_4665_1_170 B ec73929_4665_1_64 ec73929_4665_1_11 (ec73929_4665_1_166 B) (ec73929_4665_1_171 B)

omit hf g [Fact p.Prime] in
theorem ec73929_4665_1_185 :
    ∀ (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 46800) ec73929_4665_1_68 (ec73929_4665_1_168 B) ec73929_4665_1_60 (ec73929_4665_1_164 B) :=
  fun (B : Real) ↦ ec73929_4665_1_170 B ec73929_4665_1_60 ec73929_4665_1_9 (ec73929_4665_1_164 B) (ec73929_4665_1_183 B)

omit hf g [Fact p.Prime] in
theorem ec73929_4665_1_188 :
    ∀ (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 46800) ec73929_4665_1_68 (ec73929_4665_1_168 B) ec73929_4665_1_54 (ec73929_4665_1_161 B) :=
  fun (B : Real) ↦ ec73929_4665_1_170 B ec73929_4665_1_54 ec73929_4665_1_13 (ec73929_4665_1_161 B) (ec73929_4665_1_185 B)

omit hf g [Fact p.Prime] in
theorem ec73929_4665_1_189 :
    ∀ (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 46800) ec73929_4665_1_68 (ec73929_4665_1_168 B) ec73929_4665_1_53 (ec73929_4665_1_159 B) :=
  fun (B : Real) ↦ ec73929_4665_1_170 B ec73929_4665_1_53 ec73929_4665_1_12 (ec73929_4665_1_159 B) (ec73929_4665_1_188 B)

omit hf g [Fact p.Prime] in
theorem ec73929_4665_1_190 :
    ∀ (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 46800) ec73929_4665_1_68 (ec73929_4665_1_168 B) ec73929_4665_1_52 (ec73929_4665_1_154 B) :=
  fun (B : Real) ↦ ec73929_4665_1_170 B ec73929_4665_1_52 (ec73929_4665_1_109 B) (ec73929_4665_1_154 B) (ec73929_4665_1_189 B)

omit hf g [Fact p.Prime] in
theorem ec73929_4665_1_191 :
    ∀ (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 46800) ec73929_4665_1_68 (ec73929_4665_1_168 B) ec73929_4665_1_45 (ec73929_4665_1_147 B) :=
  fun (B : Real) ↦ ec73929_4665_1_170 B ec73929_4665_1_45 ec73929_4665_1_95 (ec73929_4665_1_147 B) (ec73929_4665_1_190 B)

omit hf g [Fact p.Prime] in
theorem ec73929_4665_1_193 :
    ∀ (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 46800) ec73929_4665_1_68 (ec73929_4665_1_168 B) ec73929_4665_1_36 (ec73929_4665_1_137 B) :=
  fun (B : Real) ↦ ec73929_4665_1_170 B ec73929_4665_1_36 (ec73929_4665_1_6 B) (ec73929_4665_1_137 B) (ec73929_4665_1_191 B)

omit hf g [Fact p.Prime] in
theorem ec73929_4665_1_194 :
    ∀ (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 46800) ec73929_4665_1_68 (ec73929_4665_1_168 B) ec73929_4665_1_32 ec73929_4665_1_108 :=
  fun (B : Real) ↦ ec73929_4665_1_170 B ec73929_4665_1_32 (ec73929_4665_1_62 B) ec73929_4665_1_108 (ec73929_4665_1_193 B)

omit hf g [Fact p.Prime] in
theorem ec73929_4665_1_195 :
    ∀ (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 46800) ec73929_4665_1_68 (ec73929_4665_1_168 B) ec73929_4665_1_18 ec73929_4665_1_63 :=
  fun (B : Real) ↦ ec73929_4665_1_170 B ec73929_4665_1_18 ec73929_4665_1_65 ec73929_4665_1_63 (ec73929_4665_1_194 B)

omit hf g [Fact p.Prime] in
theorem ec73929_4665_1_197 :
    ∀ (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 46800) ec73929_4665_1_68 (ec73929_4665_1_168 B) ec73929_4665_1_4 ec73929_4665_1_34 :=
  fun (B : Real) ↦ ec73929_4665_1_170 B ec73929_4665_1_4 ec73929_4665_1_25 ec73929_4665_1_34 (ec73929_4665_1_195 B)

end

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_5 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) (nat_lit 1)

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_6 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 38683855340237057487273808) (nat_lit 1)

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_18 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) (nat_lit 1)

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_25 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) (nat_lit 1)

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_27 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16383000021299100) (nat_lit 1)

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_28 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) (nat_lit 1)

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_29 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1379640) (nat_lit 1)

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_35 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 74476) (nat_lit 1)

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_40 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1382920) (nat_lit 1)

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_41 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) (nat_lit 1)

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_50 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) (nat_lit 1)

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_51 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2122836) (nat_lit 1)

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_74 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16383000021299100) ec73929_4902_1_27

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_75 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1379640) ec73929_4902_1_29

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_80 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) ec73929_4902_1_50

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_81 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) ec73929_4902_1_25 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) ec73929_4902_1_25) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) ec73929_4902_1_25

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_83 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2122836) ec73929_4902_1_51

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_84 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) ec73929_4902_1_18

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_86 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) ec73929_4902_1_41

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_87 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1382920) ec73929_4902_1_40

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_88 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) ec73929_4902_1_28

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_91 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) ec73929_4902_1_25

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_95 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 38683855340237057487273808) ec73929_4902_1_6

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_97 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) ec73929_4902_1_5

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_100 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 74476) ec73929_4902_1_35

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_105 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec73929_4902_1_97

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_111 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec73929_4902_1_80

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_112 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec73929_4902_1_80

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_117 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec73929_4902_1_97

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_121 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2122836) ec73929_4902_1_83

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_122 :
    Nat :=
  ec73929_4902_1_111 (nat_lit 1)

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_123 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 74476) ec73929_4902_1_100

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_125 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1379640) ec73929_4902_1_75

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_126 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) ec73929_4902_1_84

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_127 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) ec73929_4902_1_86

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_129 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) ec73929_4902_1_88

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_130 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) ec73929_4902_1_91

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_131 :
    Nat :=
  ec73929_4902_1_112 (nat_lit 1)

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_132 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16383000021299100) ec73929_4902_1_74

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_133 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 38683855340237057487273808) ec73929_4902_1_95

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_134 :
    Nat :=
  ec73929_4902_1_105 (nat_lit 1)

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_135 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1382920) ec73929_4902_1_87

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_137 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) ec73929_4902_1_91 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) ec73929_4902_1_91) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) ec73929_4902_1_91

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_138 :
    Nat :=
  ec73929_4902_1_117 (nat_lit 1)

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_141 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec73929_4902_1_130

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_147 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec73929_4902_1_127

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_148 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec73929_4902_1_123

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_149 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec73929_4902_1_130

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_150 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec73929_4902_1_135

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_151 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec73929_4902_1_135

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_152 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec73929_4902_1_123

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_153 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec73929_4902_1_129

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_155 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec73929_4902_1_129

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_156 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec73929_4902_1_127

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_162 :
    Nat :=
  ec73929_4902_1_155 (nat_lit 1)

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_163 :
    Nat :=
  Nat.add (nat_lit 0) ec73929_4902_1_134

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_164 :
    Nat :=
  ec73929_4902_1_150 (nat_lit 1)

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_165 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2122836) ec73929_4902_1_121

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_166 :
    Nat :=
  ec73929_4902_1_141 (nat_lit 1)

omit g [Fact p.Prime] in
theorem ec73929_4902_1_167 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) ec73929_4902_1_130) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec73929_4902_1_130 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec73929_4902_1_130 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 25508) ec73929_4902_1_130

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_168 :
    Nat :=
  ec73929_4902_1_112 ec73929_4902_1_50

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_169 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16383000021299100) ec73929_4902_1_132

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_171 :
    Nat :=
  Nat.mul (nat_lit 10000000000) ec73929_4902_1_138

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_172 :
    Nat :=
  ec73929_4902_1_147 (nat_lit 1)

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_173 :
    Nat :=
  ec73929_4902_1_151 (nat_lit 1)

omit g [Fact p.Prime] in
theorem ec73929_4902_1_174 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) ec73929_4902_1_130), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec73929_4902_1_130 s ec73929_4902_1_130 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 25508) ec73929_4902_1_130

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_175 :
    Nat :=
  ec73929_4902_1_148 (nat_lit 1)

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_176 :
    Nat :=
  ec73929_4902_1_153 (nat_lit 1)

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_177 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 38683855340237057487273808) ec73929_4902_1_133

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_178 :
    Nat :=
  ec73929_4902_1_149 (nat_lit 1)

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_179 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) ec73929_4902_1_126

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_180 :
    Nat :=
  Nat.mul (nat_lit 70) ec73929_4902_1_122

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_181 :
    Nat :=
  ec73929_4902_1_156 (nat_lit 1)

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_182 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1379640) ec73929_4902_1_125

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_185 :
    Nat :=
  ec73929_4902_1_105 ec73929_4902_1_5

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_188 :
    Nat :=
  ec73929_4902_1_111 ec73929_4902_1_50

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_191 :
    Nat :=
  ec73929_4902_1_152 (nat_lit 1)

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_193 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec73929_4902_1_179

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_194 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec73929_4902_1_179

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_196 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec73929_4902_1_182

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_197 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec73929_4902_1_182

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_203 :
    Nat :=
  Nat.mul (nat_lit 5865) ec73929_4902_1_178

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_205 :
    Nat :=
  ec73929_4902_1_147 ec73929_4902_1_41

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_207 :
    Nat :=
  ec73929_4902_1_194 (nat_lit 1)

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_209 :
    Nat :=
  Nat.mul (nat_lit 20493) ec73929_4902_1_164

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_212 :
    Nat :=
  Nat.mul (nat_lit 100) ec73929_4902_1_168

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_213 :
    Nat :=
  ec73929_4902_1_152 ec73929_4902_1_35

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_217 :
    Nat :=
  Nat.mul (nat_lit 69) ec73929_4902_1_176

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_218 :
    Nat :=
  Nat.mul (nat_lit 5865) ec73929_4902_1_166

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_224 :
    Nat :=
  ec73929_4902_1_151 ec73929_4902_1_40

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_225 :
    Nat :=
  Nat.mul (nat_lit 5865) ec73929_4902_1_175

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_226 :
    Nat :=
  ec73929_4902_1_193 (nat_lit 1)

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_228 :
    Nat :=
  ec73929_4902_1_156 ec73929_4902_1_41

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_229 :
    Nat :=
  ec73929_4902_1_141 ec73929_4902_1_25

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_230 :
    Nat :=
  ec73929_4902_1_148 ec73929_4902_1_35

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_231 :
    Nat :=
  ec73929_4902_1_149 ec73929_4902_1_25

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_232 :
    Nat :=
  Nat.mul (nat_lit 69) ec73929_4902_1_172

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_235 :
    Nat :=
  ec73929_4902_1_197 (nat_lit 1)

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_237 :
    Nat :=
  ec73929_4902_1_155 ec73929_4902_1_28

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_238 :
    Nat :=
  ec73929_4902_1_196 (nat_lit 1)

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_239 :
    Nat :=
  ec73929_4902_1_153 ec73929_4902_1_28

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_240 :
    Nat :=
  ec73929_4902_1_150 ec73929_4902_1_40

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_244 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 9999999999)) ec73929_4902_1_163

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_257 :
    Nat :=
  Nat.mul (nat_lit 100) ec73929_4902_1_237

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_258 :
    Nat :=
  ec73929_4902_1_141 ec73929_4902_1_91

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_259 :
    Nat :=
  ec73929_4902_1_148 ec73929_4902_1_100

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_260 :
    Nat :=
  ec73929_4902_1_197 ec73929_4902_1_29

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_261 :
    Nat :=
  Nat.mul (nat_lit 100) ec73929_4902_1_228

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_262 :
    Nat :=
  ec73929_4902_1_156 ec73929_4902_1_86

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_266 :
    Nat :=
  Nat.mul (nat_lit 3) ec73929_4902_1_230

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_267 :
    Nat :=
  ec73929_4902_1_150 ec73929_4902_1_87

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_268 :
    Nat :=
  ec73929_4902_1_196 ec73929_4902_1_29

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_269 :
    Nat :=
  ec73929_4902_1_152 ec73929_4902_1_100

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_270 :
    Nat :=
  ec73929_4902_1_149 ec73929_4902_1_91

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_272 :
    Nat :=
  Nat.mul (nat_lit 20493) ec73929_4902_1_207

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_274 :
    Nat :=
  Nat.mul (nat_lit 256) ec73929_4902_1_213

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_275 :
    Nat :=
  Nat.add (nat_lit 0) ec73929_4902_1_238

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_277 :
    Nat :=
  ec73929_4902_1_151 ec73929_4902_1_87

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_278 :
    Nat :=
  ec73929_4902_1_153 ec73929_4902_1_88

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_279 :
    Nat :=
  ec73929_4902_1_193 ec73929_4902_1_18

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_280 :
    Nat :=
  ec73929_4902_1_147 ec73929_4902_1_86

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_281 :
    Nat :=
  ec73929_4902_1_155 ec73929_4902_1_88

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_283 :
    Nat :=
  Nat.mul (nat_lit 256) ec73929_4902_1_229

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_284 :
    Nat :=
  Nat.mul (nat_lit 594) ec73929_4902_1_205

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_285 :
    Nat :=
  Nat.mul (nat_lit 7) ec73929_4902_1_238

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_286 :
    Nat :=
  ec73929_4902_1_194 ec73929_4902_1_18

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_287 :
    Nat :=
  Nat.mul (nat_lit 17595) ec73929_4902_1_235

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_288 :
    Nat :=
  Nat.mul (nat_lit 69) ec73929_4902_1_207

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_294 :
    Nat :=
  ec73929_4902_1_196 ec73929_4902_1_75

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_295 :
    Nat :=
  Nat.mul (nat_lit 256) ec73929_4902_1_262

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_299 :
    Nat :=
  Nat.mul (nat_lit 10) ec73929_4902_1_267

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_301 :
    Nat :=
  Nat.mul (nat_lit 12800) ec73929_4902_1_277

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_302 :
    Nat :=
  ec73929_4902_1_193 ec73929_4902_1_84

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_303 :
    Nat :=
  Nat.add ec73929_4902_1_260 (nat_lit 0)

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_304 :
    Nat :=
  Nat.mul (nat_lit 256) ec73929_4902_1_270

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_306 :
    Nat :=
  ec73929_4902_1_194 ec73929_4902_1_84

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_310 :
    Nat :=
  ec73929_4902_1_197 ec73929_4902_1_75

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_314 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 61261)) ec73929_4902_1_275

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_315 :
    Nat :=
  Nat.mul (nat_lit 10) ec73929_4902_1_306

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_316 :
    Nat :=
  Nat.mul (nat_lit 100) ec73929_4902_1_302

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_317 :
    Nat :=
  Nat.mul (nat_lit 64) ec73929_4902_1_294

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_318 :
    Nat :=
  ec73929_4902_1_193 ec73929_4902_1_126

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_319 :
    Nat :=
  Nat.mul (nat_lit 10) ec73929_4902_1_310

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_321 :
    Nat :=
  ec73929_4902_1_194 ec73929_4902_1_126

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_327 :
    Nat :=
  ec73929_4902_1_196 ec73929_4902_1_125

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_331 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 2559)) ec73929_4902_1_303

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_334 :
    Nat :=
  Nat.mul (nat_lit 1280) ec73929_4902_1_318

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_335 :
    Nat :=
  Nat.mul (nat_lit 256) ec73929_4902_1_327

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_337 :
    Nat :=
  Nat.add ec73929_4902_1_171 ec73929_4902_1_185

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_374 :
    Nat :=
  Nat.add ec73929_4902_1_258 ec73929_4902_1_231

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_375 :
    Nat :=
  Nat.add ec73929_4902_1_239 ec73929_4902_1_281

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_376 :
    Nat :=
  Nat.add ec73929_4902_1_217 ec73929_4902_1_257

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_381 :
    Nat :=
  Nat.add ec73929_4902_1_225 ec73929_4902_1_274

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_384 :
    Nat :=
  Nat.add ec73929_4902_1_232 ec73929_4902_1_261

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_398 :
    Nat :=
  Nat.add ec73929_4902_1_218 ec73929_4902_1_304

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_401 :
    Nat :=
  Nat.add ec73929_4902_1_209 ec73929_4902_1_301

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_405 :
    Nat :=
  Nat.add ec73929_4902_1_266 ec73929_4902_1_269

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_407 :
    Nat :=
  Nat.add ec73929_4902_1_299 ec73929_4902_1_224

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_410 :
    Nat :=
  ec73929_4902_1_15 ec73929_4902_1_375

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_411 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 593)) ec73929_4902_1_384

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_413 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 2)) ec73929_4902_1_381

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_414 :
    Nat :=
  ec73929_4902_1_46 ec73929_4902_1_374

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_416 :
    Nat :=
  Nat.add ec73929_4902_1_284 ec73929_4902_1_295

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_428 :
    Nat :=
  ec73929_4902_1_0 ec73929_4902_1_401

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_429 :
    Nat :=
  ec73929_4902_1_19 ec73929_4902_1_407

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_430 :
    Nat :=
  ec73929_4902_1_46 ec73929_4902_1_405

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_440 :
    Nat :=
  Nat.add ec73929_4902_1_288 ec73929_4902_1_316

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_443 :
    Nat :=
  Nat.add ec73929_4902_1_319 ec73929_4902_1_285

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_448 :
    Nat :=
  ec73929_4902_1_15 ec73929_4902_1_416

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_453 :
    Nat :=
  Nat.add ec73929_4902_1_287 ec73929_4902_1_335

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_458 :
    Nat :=
  Nat.add ec73929_4902_1_272 ec73929_4902_1_334

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_462 :
    Nat :=
  ec73929_4902_1_19 ec73929_4902_1_440

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_464 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 16383)) ec73929_4902_1_443

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_474 :
    Nat :=
  Nat.add ec73929_4902_1_315 ec73929_4902_1_321

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_479 :
    Nat :=
  ec73929_4902_1_15 ec73929_4902_1_458

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_482 :
    Nat :=
  ec73929_4902_1_0 ec73929_4902_1_453

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_557 :
    Nat :=
  Nat.add ec73929_4902_1_474 ec73929_4902_1_279

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_565 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 127999)) ec73929_4902_1_557

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_568 :
    Nat :=
  Nat.add ec73929_4902_1_482 ec73929_4902_1_314

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_570 :
    Nat :=
  Nat.add ec73929_4902_1_331 ec73929_4902_1_464

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_596 :
    Nat :=
  Nat.add ec73929_4902_1_398 ec73929_4902_1_414

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_713 :
    Nat :=
  Nat.add ec73929_4902_1_479 ec73929_4902_1_565

/-! ## Single correction -/

/-! ## Correcting -/

omit g [Fact p.Prime] in
theorem ec73929_6895_1_99 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) {a₁ a₂ : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p)} (f : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p) → Prop), @Eq.{1} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p)) a₁ a₂ → @Eq.{1} Prop (f a₁) (f a₂) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) ↦ @congrArg.{1, 1} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p)) Prop

omit g [Fact p.Prime] in
theorem ec73929_6895_1_109 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) {p_1 : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) → Prop} (w : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)), p_1 w → @Exists.{1} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) p_1 :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ @Exists.intro.{1} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0))

omit g [Fact p.Prime] in
theorem ec73929_6895_1_113 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) {p_1 : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) → Prop} (h : @Exists.{1} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) fun (x : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) ↦ p_1 x), p_1 (@Classical.choose.{1} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) p_1 h) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ @Classical.choose_spec.{1} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0))

omit g [Fact p.Prime] in
theorem ec73929_6895_1_116 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) {a₁ a₂ : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)} (f : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) → Prop), @Eq.{1} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) a₁ a₂ → @Eq.{1} Prop (f a₁) (f a₂) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ @congrArg.{1, 1} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) Prop

omit g [Fact p.Prime] in
theorem ec73929_6895_1_119 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) {p_1 : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) → Prop} {motive : @Exists.{1} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) p_1 → Prop} (t : @Exists.{1} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) p_1), (∀ (w : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (h : p_1 w), motive (@Exists.intro.{1} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) p_1 w h)) → motive t :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ @Exists.casesOn.{1} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0))

omit g [Fact p.Prime] in
theorem ec73929_6895_1_225 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)), @NonUnitalAlgHomClass.{0, 0, 0, 0} (@AlgHom.{0, 0, 0} (ZMod p) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (ec73929_6895_1_59 p ec_h0) (ec73929_6895_1_155 B K H a p ec_h0) (ec73929_6895_1_151 B K H a p ec_h0) (ec73929_6895_1_181 B K H a p ec_h0) (ec73929_6895_1_178 B K H a p ec_h0)) (ZMod p) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (@Semiring.toMonoid.{0} (ZMod p) (@CommSemiring.toSemiring.{0} (ZMod p) (ec73929_6895_1_59 p ec_h0))) (@NonAssocSemiring.toNonUnitalNonAssocSemiring.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (@Semiring.toNonAssocSemiring.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (ec73929_6895_1_155 B K H a p ec_h0))) (@NonAssocSemiring.toNonUnitalNonAssocSemiring.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (@Semiring.toNonAssocSemiring.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (ec73929_6895_1_151 B K H a p ec_h0))) (@Module.toDistribMulAction.{0, 0} (ZMod p) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (@CommSemiring.toSemiring.{0} (ZMod p) (ec73929_6895_1_59 p ec_h0)) (@Semiring.toAddCommMonoid.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (ec73929_6895_1_155 B K H a p ec_h0)) (@Algebra.toModule.{0, 0} (ZMod p) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (ec73929_6895_1_59 p ec_h0) (ec73929_6895_1_155 B K H a p ec_h0) (ec73929_6895_1_181 B K H a p ec_h0))) (@Module.toDistribMulAction.{0, 0} (ZMod p) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (@CommSemiring.toSemiring.{0} (ZMod p) (ec73929_6895_1_59 p ec_h0)) (@Semiring.toAddCommMonoid.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (ec73929_6895_1_151 B K H a p ec_h0)) (@Algebra.toModule.{0, 0} (ZMod p) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (ec73929_6895_1_59 p ec_h0) (ec73929_6895_1_151 B K H a p ec_h0) (ec73929_6895_1_178 B K H a p ec_h0))) (ec73929_6895_1_210 B K H a p ec_h0) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ @AlgHom.instNonUnitalAlgHomClassOfAlgHomClass.{0, 0, 0, 0} (@AlgHom.{0, 0, 0} (ZMod p) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (ec73929_6895_1_59 p ec_h0) (ec73929_6895_1_155 B K H a p ec_h0) (ec73929_6895_1_151 B K H a p ec_h0) (ec73929_6895_1_181 B K H a p ec_h0) (ec73929_6895_1_178 B K H a p ec_h0)) (ZMod p) (ec73929_6895_1_59 p ec_h0) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (ec73929_6895_1_155 B K H a p ec_h0) (ec73929_6895_1_151 B K H a p ec_h0) (ec73929_6895_1_181 B K H a p ec_h0) (ec73929_6895_1_178 B K H a p ec_h0) (ec73929_6895_1_210 B K H a p ec_h0) (@ec73929_6895_1_12 p (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (ec73929_6895_1_59 p ec_h0) (ec73929_6895_1_155 B K H a p ec_h0) (ec73929_6895_1_151 B K H a p ec_h0) (ec73929_6895_1_181 B K H a p ec_h0) (ec73929_6895_1_178 B K H a p ec_h0))

omit g [Fact p.Prime] in
theorem ec73929_6895_1_227 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)), @AddMonoidHomClass.{0, 0, 0} (@AlgHom.{0, 0, 0} (ZMod p) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p)) (ZMod p) (ec73929_6895_1_35 p) (ec73929_6895_1_143 B K H a p) (ec73929_6895_1_55 p) (ec73929_6895_1_166 B K H a p) (ec73929_6895_1_54 p)) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p)) (ZMod p) (@AddZeroClass.toAddZero.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p)) (@AddMonoid.toAddZeroClass.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p)) (@AddCommMonoid.toAddMonoid.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p)) (@NonUnitalNonAssocSemiring.toAddCommMonoid.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p)) (ec73929_6895_1_185 B K H a p))))) (@AddZeroClass.toAddZero.{0} (ZMod p) (@AddMonoid.toAddZeroClass.{0} (ZMod p) (ec73929_6895_1_11 p (@NonUnitalNonAssocSemiring.toAddCommMonoid.{0} (ZMod p) (ec73929_6895_1_88 p ec_h0))))) (ec73929_6895_1_196 B K H a p) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ @DistribMulActionSemiHomClass.toAddMonoidHomClass.{0, 0, 0, 0, 0} (@AlgHom.{0, 0, 0} (ZMod p) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p)) (ZMod p) (ec73929_6895_1_35 p) (ec73929_6895_1_143 B K H a p) (ec73929_6895_1_55 p) (ec73929_6895_1_166 B K H a p) (ec73929_6895_1_54 p)) (ZMod p) (ZMod p) (@DFunLike.coe.{1, 1, 1} (outParam.{1} (@MonoidHom.{0, 0} (ZMod p) (ZMod p) (ec73929_6895_1_85 p) (ec73929_6895_1_85 p))) (ZMod p) (fun (x : ZMod p) ↦ ZMod p) (ec73929_6895_1_37 p (ec73929_6895_1_85 p) (ec73929_6895_1_85 p)) (ec73929_6895_1_101 p)) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p)) (ZMod p) (ec73929_6895_1_62 p) (ec73929_6895_1_62 p) (@AddCommMonoid.toAddMonoid.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p)) (@NonUnitalNonAssocSemiring.toAddCommMonoid.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p)) (ec73929_6895_1_185 B K H a p))) (ec73929_6895_1_11 p (@NonUnitalNonAssocSemiring.toAddCommMonoid.{0} (ZMod p) (ec73929_6895_1_88 p ec_h0))) (ec73929_6895_1_205 B K H a p) (ec73929_6895_1_165 p ec_h0) (ec73929_6895_1_196 B K H a p) (@NonUnitalAlgSemiHomClass.toDistribMulActionSemiHomClass.{0, 0, 0, 0, 0} (@AlgHom.{0, 0, 0} (ZMod p) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p)) (ZMod p) (ec73929_6895_1_35 p) (ec73929_6895_1_143 B K H a p) (ec73929_6895_1_55 p) (ec73929_6895_1_166 B K H a p) (ec73929_6895_1_54 p)) (ZMod p) (ZMod p) (ec73929_6895_1_62 p) (ec73929_6895_1_62 p) (ec73929_6895_1_101 p) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p)) (ZMod p) (ec73929_6895_1_185 B K H a p) (ec73929_6895_1_88 p ec_h0) (ec73929_6895_1_205 B K H a p) (ec73929_6895_1_165 p ec_h0) (ec73929_6895_1_196 B K H a p) (@AlgHom.instNonUnitalAlgHomClassOfAlgHomClass.{0, 0, 0, 0} (@AlgHom.{0, 0, 0} (ZMod p) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p)) (ZMod p) (ec73929_6895_1_35 p) (ec73929_6895_1_143 B K H a p) (ec73929_6895_1_55 p) (ec73929_6895_1_166 B K H a p) (ec73929_6895_1_54 p)) (ZMod p) (ec73929_6895_1_35 p) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p)) (ZMod p) (ec73929_6895_1_143 B K H a p) (ec73929_6895_1_71 p ec_h0) (ec73929_6895_1_166 B K H a p) (ec73929_6895_1_54 p) (ec73929_6895_1_196 B K H a p) (@ec73929_6895_1_12 p (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p)) (ZMod p) (ec73929_6895_1_35 p) (ec73929_6895_1_143 B K H a p) (ec73929_6895_1_55 p) (ec73929_6895_1_166 B K H a p) (ec73929_6895_1_54 p))))

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_230 :
    (p : Nat) → Fact (Nat.Prime p) → Semiring.{0} (ZMod p) :=
  fun (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_71 p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_238 :
    (p : Nat) → Fact (Nat.Prime p) → AddCommMonoid.{0} (ZMod p) :=
  fun (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_76 p ec_h0

omit g [Fact p.Prime] in
theorem ec73929_6895_1_252 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) {D E D' E' : Real} {f : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))}, @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.DegreeEnergyBounds (ec73929_6895_1_39 B K H a) p (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) D E f → @LE.le.{0} Real Real.instLE D D' → @LE.le.{0} Real Real.instLE E E' → @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.DegreeEnergyBounds (ec73929_6895_1_39 B K H a) p (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) D' E' f :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) ↦ @ec73929_6895_1_66 B K H a p

omit g [Fact p.Prime] in
theorem ec73929_6895_1_253 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) {a₁ a₂ : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p)} (f : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p) → Prop), @Eq.{1} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p)) a₁ a₂ → @Eq.{1} Prop (f a₁) (f a₂) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) ↦ @ec73929_6895_1_99 B K H a p

omit g [Fact p.Prime] in
theorem ec73929_6895_1_256 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) {D E : Real} {f : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))}, @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.DegreeEnergyBounds (ec73929_6895_1_39 B K H a) p (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) D E f → @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (ec73929_6895_1_39 B K H a))) (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p)) (@OAI.NumberTheory.ABC.Witt.wt.{0} (ec73929_6895_1_39 B K H a) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) p) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) D (@Nat.cast.{0} Real Real.instNatCast (OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.lastWeight p (ec73929_6895_1_39 B K H a)))) f :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) ↦ @ec73929_6895_1_65 B K H a p

omit g [Fact p.Prime] in
theorem ec73929_6895_1_261 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) {D E : Real} {f : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))}, @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.DegreeEnergyBounds (ec73929_6895_1_39 B K H a) p (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) D E f → @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (ec73929_6895_1_39 B K H a))) (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p)) (@OAI.NumberTheory.ABC.Witt.energy.{0} (ec73929_6895_1_39 B K H a) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) p) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) E (@Nat.cast.{0} Real Real.instNatCast (OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.lastWeight p (ec73929_6895_1_39 B K H a)))) f :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) ↦ @ec73929_6895_1_68 B K H a p

omit g [Fact p.Prime] in
theorem ec73929_6895_1_262 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) {D E : Real} {α : Type} (inst : Fintype.{0} α) {F : α → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))}, (∀ (i : α), @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.DegreeEnergyBounds (ec73929_6895_1_39 B K H a) p (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) D E (F i)) → @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.DegreeEnergyBounds (ec73929_6895_1_39 B K H a) p (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) D E (@Finset.sum.{0, 0} α (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))) (@AddMonoidAlgebra.instAddCommMonoid.{0, 0} (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (ec73929_6895_1_39 B K H a))) Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{0} (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p)))) (@Finset.univ.{0} α inst) fun (i : α) ↦ F i) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) ↦ @ec73929_6895_1_67 B K H a p

omit g [Fact p.Prime] in
theorem ec73929_6895_1_272 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) {a₁ a₂ : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)} (f : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) → Prop), @Eq.{1} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) a₁ a₂ → @Eq.{1} Prop (f a₁) (f a₂) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ @ec73929_6895_1_116 B K H a p ec_h0

omit g [Fact p.Prime] in
theorem ec73929_6895_1_282 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) {p_1 : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) → Prop} (w : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)), p_1 w → @Exists.{1} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) p_1 :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ @ec73929_6895_1_109 B K H a p ec_h0

omit g [Fact p.Prime] in
theorem ec73929_6895_1_290 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)), @AddMonoidHomClass.{0, 0, 0} (@AlgHom.{0, 0, 0} (ZMod p) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p)) (ZMod p) (ec73929_6895_1_35 p) (ec73929_6895_1_143 B K H a p) (ec73929_6895_1_55 p) (ec73929_6895_1_166 B K H a p) (ec73929_6895_1_54 p)) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p)) (ZMod p) (@AddZeroClass.toAddZero.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p)) (@AddMonoid.toAddZeroClass.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p)) (@AddCommMonoid.toAddMonoid.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p)) (@NonUnitalNonAssocSemiring.toAddCommMonoid.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p)) (ec73929_6895_1_185 B K H a p))))) (@AddZeroClass.toAddZero.{0} (ZMod p) (@AddMonoid.toAddZeroClass.{0} (ZMod p) (ec73929_6895_1_11 p (@NonUnitalNonAssocSemiring.toAddCommMonoid.{0} (ZMod p) (ec73929_6895_1_88 p ec_h0))))) (ec73929_6895_1_196 B K H a p) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_227 B K H a p ec_h0

omit g [Fact p.Prime] in
theorem ec73929_6895_1_297 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)), @NonUnitalAlgHomClass.{0, 0, 0, 0} (@AlgHom.{0, 0, 0} (ZMod p) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (ec73929_6895_1_59 p ec_h0) (ec73929_6895_1_155 B K H a p ec_h0) (ec73929_6895_1_151 B K H a p ec_h0) (ec73929_6895_1_181 B K H a p ec_h0) (ec73929_6895_1_178 B K H a p ec_h0)) (ZMod p) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (@Semiring.toMonoid.{0} (ZMod p) (@CommSemiring.toSemiring.{0} (ZMod p) (ec73929_6895_1_59 p ec_h0))) (@NonAssocSemiring.toNonUnitalNonAssocSemiring.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (@Semiring.toNonAssocSemiring.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (ec73929_6895_1_155 B K H a p ec_h0))) (@NonAssocSemiring.toNonUnitalNonAssocSemiring.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (@Semiring.toNonAssocSemiring.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (ec73929_6895_1_151 B K H a p ec_h0))) (@Module.toDistribMulAction.{0, 0} (ZMod p) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (@CommSemiring.toSemiring.{0} (ZMod p) (ec73929_6895_1_59 p ec_h0)) (@Semiring.toAddCommMonoid.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (ec73929_6895_1_155 B K H a p ec_h0)) (@Algebra.toModule.{0, 0} (ZMod p) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (ec73929_6895_1_59 p ec_h0) (ec73929_6895_1_155 B K H a p ec_h0) (ec73929_6895_1_181 B K H a p ec_h0))) (@Module.toDistribMulAction.{0, 0} (ZMod p) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (@CommSemiring.toSemiring.{0} (ZMod p) (ec73929_6895_1_59 p ec_h0)) (@Semiring.toAddCommMonoid.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (ec73929_6895_1_151 B K H a p ec_h0)) (@Algebra.toModule.{0, 0} (ZMod p) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (ec73929_6895_1_59 p ec_h0) (ec73929_6895_1_151 B K H a p ec_h0) (ec73929_6895_1_178 B K H a p ec_h0))) (ec73929_6895_1_210 B K H a p ec_h0) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_225 B K H a p ec_h0

omit g [Fact p.Prime] in
theorem ec73929_6895_1_299 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) {p_1 : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) → Prop} (h : @Exists.{1} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) fun (x : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) ↦ p_1 x), p_1 (@Classical.choose.{1} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) p_1 h) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ @ec73929_6895_1_113 B K H a p ec_h0

omit g [Fact p.Prime] in
theorem ec73929_6895_1_300 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) {p_1 : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) → Prop} {motive : @Exists.{1} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) p_1 → Prop} (t : @Exists.{1} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) p_1), (∀ (w : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (h : p_1 w), motive (@Exists.intro.{1} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) p_1 w h)) → motive t :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ @ec73929_6895_1_119 B K H a p ec_h0

omit g [Fact p.Prime] in
theorem ec73929_6895_1_319 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (I : Type) {p_1 : (I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_247 B K H a) (ZMod p) (ec73929_6895_1_235 p ec_h0)) → Prop} {motive : @Exists.{1} (I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_247 B K H a) (ZMod p) (ec73929_6895_1_235 p ec_h0)) p_1 → Prop} (t : @Exists.{1} (I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_247 B K H a) (ZMod p) (ec73929_6895_1_235 p ec_h0)) p_1), (∀ (w : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_247 B K H a) (ZMod p) (ec73929_6895_1_235 p ec_h0)) (h : p_1 w), motive (@Exists.intro.{1} (I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_247 B K H a) (ZMod p) (ec73929_6895_1_235 p ec_h0)) p_1 w h)) → motive t :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (I : Type) ↦ @Exists.casesOn.{1} (I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_247 B K H a) (ZMod p) (ec73929_6895_1_235 p ec_h0))

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_328 :
    (p : Nat) → Fact (Nat.Prime p) → AddCommMonoid.{0} (ZMod p) :=
  fun (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_238 p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_333 :
    (p : Nat) → Fact (Nat.Prime p) → Semiring.{0} (ZMod p) :=
  fun (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_230 p ec_h0

omit g [Fact p.Prime] in
theorem ec73929_6895_1_347 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) {D E : Real} {α : Type} (inst : Fintype.{0} α) {F : α → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))}, (∀ (i : α), @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.DegreeEnergyBounds (ec73929_6895_1_39 B K H a) p (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) D E (F i)) → @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.DegreeEnergyBounds (ec73929_6895_1_39 B K H a) p (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) D E (@Finset.sum.{0, 0} α (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))) (@AddMonoidAlgebra.instAddCommMonoid.{0, 0} (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (ec73929_6895_1_39 B K H a))) Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{0} (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p)))) (@Finset.univ.{0} α inst) fun (i : α) ↦ F i) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) ↦ @ec73929_6895_1_262 B K H a p

omit g [Fact p.Prime] in
theorem ec73929_6895_1_348 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) {D E D' E' : Real} {f : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))}, @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.DegreeEnergyBounds (ec73929_6895_1_39 B K H a) p (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) D E f → @LE.le.{0} Real Real.instLE D D' → @LE.le.{0} Real Real.instLE E E' → @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.DegreeEnergyBounds (ec73929_6895_1_39 B K H a) p (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) D' E' f :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) ↦ @ec73929_6895_1_252 B K H a p

omit g [Fact p.Prime] in
theorem ec73929_6895_1_350 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) {D E : Real} {f : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))}, @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.DegreeEnergyBounds (ec73929_6895_1_39 B K H a) p (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) D E f → @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (ec73929_6895_1_39 B K H a))) (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p)) (@OAI.NumberTheory.ABC.Witt.wt.{0} (ec73929_6895_1_39 B K H a) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) p) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) D (@Nat.cast.{0} Real Real.instNatCast (OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.lastWeight p (ec73929_6895_1_39 B K H a)))) f :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) ↦ @ec73929_6895_1_256 B K H a p

omit g [Fact p.Prime] in
theorem ec73929_6895_1_356 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) {D E : Real} {f : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))}, @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.DegreeEnergyBounds (ec73929_6895_1_39 B K H a) p (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) D E f → @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (ec73929_6895_1_39 B K H a))) (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p)) (@OAI.NumberTheory.ABC.Witt.energy.{0} (ec73929_6895_1_39 B K H a) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) p) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) E (@Nat.cast.{0} Real Real.instNatCast (OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.lastWeight p (ec73929_6895_1_39 B K H a)))) f :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) ↦ @ec73929_6895_1_261 B K H a p

omit g [Fact p.Prime] in
theorem ec73929_6895_1_358 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) {a₁ a₂ : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p)} (f : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p) → Prop), @Eq.{1} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p)) a₁ a₂ → @Eq.{1} Prop (f a₁) (f a₂) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) ↦ @ec73929_6895_1_253 B K H a p

omit g [Fact p.Prime] in
theorem ec73929_6895_1_365 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) {p_1 : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) → Prop} (w : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)), p_1 w → @Exists.{1} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) p_1 :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ @ec73929_6895_1_282 B K H a p ec_h0

omit g [Fact p.Prime] in
theorem ec73929_6895_1_379 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) {a₁ a₂ : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)} (f : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) → Prop), @Eq.{1} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) a₁ a₂ → @Eq.{1} Prop (f a₁) (f a₂) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ @ec73929_6895_1_272 B K H a p ec_h0

omit g [Fact p.Prime] in
theorem ec73929_6895_1_385 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) {p_1 : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) → Prop} (h : @Exists.{1} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) fun (x : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) ↦ p_1 x), p_1 (@Classical.choose.{1} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) p_1 h) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ @ec73929_6895_1_299 B K H a p ec_h0

omit g [Fact p.Prime] in
theorem ec73929_6895_1_387 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)), @AddMonoidHomClass.{0, 0, 0} (@AlgHom.{0, 0, 0} (ZMod p) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p)) (ZMod p) (ec73929_6895_1_35 p) (ec73929_6895_1_143 B K H a p) (ec73929_6895_1_55 p) (ec73929_6895_1_166 B K H a p) (ec73929_6895_1_54 p)) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p)) (ZMod p) (@AddZeroClass.toAddZero.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p)) (@AddMonoid.toAddZeroClass.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p)) (@AddCommMonoid.toAddMonoid.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p)) (@NonUnitalNonAssocSemiring.toAddCommMonoid.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p)) (ec73929_6895_1_185 B K H a p))))) (@AddZeroClass.toAddZero.{0} (ZMod p) (@AddMonoid.toAddZeroClass.{0} (ZMod p) (ec73929_6895_1_11 p (@NonUnitalNonAssocSemiring.toAddCommMonoid.{0} (ZMod p) (ec73929_6895_1_88 p ec_h0))))) (ec73929_6895_1_196 B K H a p) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_290 B K H a p ec_h0

omit g [Fact p.Prime] in
theorem ec73929_6895_1_395 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) {p_1 : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) → Prop} {motive : @Exists.{1} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) p_1 → Prop} (t : @Exists.{1} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) p_1), (∀ (w : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (h : p_1 w), motive (@Exists.intro.{1} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) p_1 w h)) → motive t :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ @ec73929_6895_1_300 B K H a p ec_h0

omit g [Fact p.Prime] in
theorem ec73929_6895_1_406 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)), @NonUnitalAlgHomClass.{0, 0, 0, 0} (@AlgHom.{0, 0, 0} (ZMod p) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (ec73929_6895_1_59 p ec_h0) (ec73929_6895_1_155 B K H a p ec_h0) (ec73929_6895_1_151 B K H a p ec_h0) (ec73929_6895_1_181 B K H a p ec_h0) (ec73929_6895_1_178 B K H a p ec_h0)) (ZMod p) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (@Semiring.toMonoid.{0} (ZMod p) (@CommSemiring.toSemiring.{0} (ZMod p) (ec73929_6895_1_59 p ec_h0))) (@NonAssocSemiring.toNonUnitalNonAssocSemiring.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (@Semiring.toNonAssocSemiring.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (ec73929_6895_1_155 B K H a p ec_h0))) (@NonAssocSemiring.toNonUnitalNonAssocSemiring.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (@Semiring.toNonAssocSemiring.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (ec73929_6895_1_151 B K H a p ec_h0))) (@Module.toDistribMulAction.{0, 0} (ZMod p) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (@CommSemiring.toSemiring.{0} (ZMod p) (ec73929_6895_1_59 p ec_h0)) (@Semiring.toAddCommMonoid.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (ec73929_6895_1_155 B K H a p ec_h0)) (@Algebra.toModule.{0, 0} (ZMod p) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (ec73929_6895_1_59 p ec_h0) (ec73929_6895_1_155 B K H a p ec_h0) (ec73929_6895_1_181 B K H a p ec_h0))) (@Module.toDistribMulAction.{0, 0} (ZMod p) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (@CommSemiring.toSemiring.{0} (ZMod p) (ec73929_6895_1_59 p ec_h0)) (@Semiring.toAddCommMonoid.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (ec73929_6895_1_151 B K H a p ec_h0)) (@Algebra.toModule.{0, 0} (ZMod p) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (ec73929_6895_1_59 p ec_h0) (ec73929_6895_1_151 B K H a p ec_h0) (ec73929_6895_1_178 B K H a p ec_h0))) (ec73929_6895_1_210 B K H a p ec_h0) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_297 B K H a p ec_h0

omit g [Fact p.Prime] in
theorem ec73929_6895_1_410 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (I : Type) {p_1 : (I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_247 B K H a) (ZMod p) (ec73929_6895_1_235 p ec_h0)) → Prop} {motive : @Exists.{1} (I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_247 B K H a) (ZMod p) (ec73929_6895_1_235 p ec_h0)) p_1 → Prop} (t : @Exists.{1} (I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_247 B K H a) (ZMod p) (ec73929_6895_1_235 p ec_h0)) p_1), (∀ (w : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_247 B K H a) (ZMod p) (ec73929_6895_1_235 p ec_h0)) (h : p_1 w), motive (@Exists.intro.{1} (I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_247 B K H a) (ZMod p) (ec73929_6895_1_235 p ec_h0)) p_1 w h)) → motive t :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (I : Type) ↦ @ec73929_6895_1_319 B K H a p ec_h0 I

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_412 :
    (p : Nat) → Fact (Nat.Prime p) → (I : Type) → Fintype.{0} I → (I → ZMod p) → ZMod p :=
  fun (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (I : Type) (fin : Fintype.{0} I) ↦ @Finset.sum.{0, 0} I (ZMod p) (ec73929_6895_1_328 p ec_h0) (ec73929_6895_1_332 I fin)

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_420 :
    (p : Nat) → Fact (Nat.Prime p) → Semiring.{0} (ZMod p) :=
  fun (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_333 p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_422 :
    (p : Nat) → Fact (Nat.Prime p) → AddCommMonoid.{0} (ZMod p) :=
  fun (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_328 p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_438 :
    (p : Nat) → Fact (Nat.Prime p) → (I : Type) → Fintype.{0} I → (I → ZMod p) → ZMod p :=
  fun (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (I : Type) (fin : Fintype.{0} I) ↦ ec73929_6895_1_412 p ec_h0 I fin

omit g [Fact p.Prime] in
theorem ec73929_6895_1_445 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) {D E D' E' : Real} {f : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))}, @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.DegreeEnergyBounds (ec73929_6895_1_39 B K H a) p (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) D E f → @LE.le.{0} Real Real.instLE D D' → @LE.le.{0} Real Real.instLE E E' → @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.DegreeEnergyBounds (ec73929_6895_1_39 B K H a) p (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) D' E' f :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) ↦ @ec73929_6895_1_348 B K H a p

omit g [Fact p.Prime] in
theorem ec73929_6895_1_446 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) {D E : Real} {f : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))}, @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.DegreeEnergyBounds (ec73929_6895_1_39 B K H a) p (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) D E f → @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (ec73929_6895_1_39 B K H a))) (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p)) (@OAI.NumberTheory.ABC.Witt.wt.{0} (ec73929_6895_1_39 B K H a) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) p) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) D (@Nat.cast.{0} Real Real.instNatCast (OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.lastWeight p (ec73929_6895_1_39 B K H a)))) f :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) ↦ @ec73929_6895_1_350 B K H a p

omit g [Fact p.Prime] in
theorem ec73929_6895_1_453 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) {D E : Real} {f : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))}, @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.DegreeEnergyBounds (ec73929_6895_1_39 B K H a) p (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) D E f → @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (ec73929_6895_1_39 B K H a))) (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p)) (@OAI.NumberTheory.ABC.Witt.energy.{0} (ec73929_6895_1_39 B K H a) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) p) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) E (@Nat.cast.{0} Real Real.instNatCast (OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.lastWeight p (ec73929_6895_1_39 B K H a)))) f :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) ↦ @ec73929_6895_1_356 B K H a p

omit g [Fact p.Prime] in
theorem ec73929_6895_1_454 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) {D E : Real} {α : Type} (inst : Fintype.{0} α) {F : α → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))}, (∀ (i : α), @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.DegreeEnergyBounds (ec73929_6895_1_39 B K H a) p (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) D E (F i)) → @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.DegreeEnergyBounds (ec73929_6895_1_39 B K H a) p (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) D E (@Finset.sum.{0, 0} α (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))) (@AddMonoidAlgebra.instAddCommMonoid.{0, 0} (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (ec73929_6895_1_39 B K H a))) Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{0} (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p)))) (@Finset.univ.{0} α inst) fun (i : α) ↦ F i) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) ↦ @ec73929_6895_1_347 B K H a p

omit g [Fact p.Prime] in
theorem ec73929_6895_1_457 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) {a₁ a₂ : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p)} (f : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p) → Prop), @Eq.{1} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p)) a₁ a₂ → @Eq.{1} Prop (f a₁) (f a₂) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) ↦ @ec73929_6895_1_358 B K H a p

omit g [Fact p.Prime] in
theorem ec73929_6895_1_469 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) {a₁ a₂ : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)} (f : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) → Prop), @Eq.{1} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) a₁ a₂ → @Eq.{1} Prop (f a₁) (f a₂) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ @ec73929_6895_1_379 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_518 :
    (p : Nat) → Fact (Nat.Prime p) → Semiring.{0} (ZMod p) :=
  fun (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_420 p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_522 :
    (p : Nat) → Fact (Nat.Prime p) → AddCommMonoid.{0} (ZMod p) :=
  fun (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_422 p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_535 :
    (p : Nat) → Fact (Nat.Prime p) → (I : Type) → Fintype.{0} I → (I → ZMod p) → ZMod p :=
  fun (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (I : Type) (fin : Fintype.{0} I) ↦ ec73929_6895_1_438 p ec_h0 I fin

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_619 :
    (p : Nat) → Fact (Nat.Prime p) → Semiring.{0} (ZMod p) :=
  fun (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_518 p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_624 :
    (p : Nat) → Fact (Nat.Prime p) → AddCommMonoid.{0} (ZMod p) :=
  fun (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_522 p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_631 :
    (p : Nat) → Fact (Nat.Prime p) → (I : Type) → Fintype.{0} I → (I → ZMod p) → ZMod p :=
  fun (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (I : Type) (fin : Fintype.{0} I) ↦ ec73929_6895_1_535 p ec_h0 I fin

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_719 :
    (p : Nat) → Fact (Nat.Prime p) → Semiring.{0} (ZMod p) :=
  fun (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_619 p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_722 :
    (p : Nat) → Fact (Nat.Prime p) → AddCommMonoid.{0} (ZMod p) :=
  fun (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_624 p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_730 :
    (p : Nat) → Fact (Nat.Prime p) → (I : Type) → Fintype.{0} I → (I → ZMod p) → ZMod p :=
  fun (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (I : Type) (fin : Fintype.{0} I) ↦ ec73929_6895_1_631 p ec_h0 I fin

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_825 :
    (p : Nat) → Fact (Nat.Prime p) → AddCommMonoid.{0} (ZMod p) :=
  fun (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_722 p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_832 :
    (p : Nat) → Fact (Nat.Prime p) → Semiring.{0} (ZMod p) :=
  fun (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_719 p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_840 :
    (p : Nat) → Fact (Nat.Prime p) → (I : Type) → Fintype.{0} I → (I → ZMod p) → ZMod p :=
  fun (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (I : Type) (fin : Fintype.{0} I) ↦ ec73929_6895_1_730 p ec_h0 I fin

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_931 :
    (p : Nat) → Fact (Nat.Prime p) → Semiring.{0} (ZMod p) :=
  fun (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_832 p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_937 :
    (p : Nat) → Fact (Nat.Prime p) → AddCommMonoid.{0} (ZMod p) :=
  fun (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_825 p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_947 :
    (p : Nat) → Fact (Nat.Prime p) → (I : Type) → Fintype.{0} I → (I → ZMod p) → ZMod p :=
  fun (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (I : Type) (fin : Fintype.{0} I) ↦ ec73929_6895_1_840 p ec_h0 I fin

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1034 :
    (p : Nat) → Fact (Nat.Prime p) → AddCommMonoid.{0} (ZMod p) :=
  fun (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_937 p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1040 :
    (p : Nat) → Fact (Nat.Prime p) → Semiring.{0} (ZMod p) :=
  fun (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_931 p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1044 :
    (p : Nat) → Fact (Nat.Prime p) → (I : Type) → Fintype.{0} I → (I → ZMod p) → ZMod p :=
  fun (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (I : Type) (fin : Fintype.{0} I) ↦ ec73929_6895_1_947 p ec_h0 I fin

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1138 :
    (p : Nat) → Fact (Nat.Prime p) → AddCommMonoid.{0} (ZMod p) :=
  fun (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_1034 p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1140 :
    (p : Nat) → Fact (Nat.Prime p) → Semiring.{0} (ZMod p) :=
  fun (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_1040 p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1153 :
    (p : Nat) → Fact (Nat.Prime p) → (I : Type) → Fintype.{0} I → (I → ZMod p) → ZMod p :=
  fun (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (I : Type) (fin : Fintype.{0} I) ↦ ec73929_6895_1_1044 p ec_h0 I fin

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1236 :
    (p : Nat) → Fact (Nat.Prime p) → Semiring.{0} (ZMod p) :=
  fun (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_1140 p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1237 :
    (p : Nat) → Fact (Nat.Prime p) → AddCommMonoid.{0} (ZMod p) :=
  fun (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_1138 p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1253 :
    (p : Nat) → Fact (Nat.Prime p) → (I : Type) → Fintype.{0} I → (I → ZMod p) → ZMod p :=
  fun (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (I : Type) (fin : Fintype.{0} I) ↦ ec73929_6895_1_1153 p ec_h0 I fin

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1340 :
    (p : Nat) → Fact (Nat.Prime p) → AddCommMonoid.{0} (ZMod p) :=
  fun (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_1237 p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1342 :
    (p : Nat) → Fact (Nat.Prime p) → Semiring.{0} (ZMod p) :=
  fun (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_1236 p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1359 :
    (p : Nat) → Fact (Nat.Prime p) → (I : Type) → Fintype.{0} I → (I → ZMod p) → ZMod p :=
  fun (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (I : Type) (fin : Fintype.{0} I) ↦ ec73929_6895_1_1253 p ec_h0 I fin

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1443 :
    (p : Nat) → Fact (Nat.Prime p) → AddCommMonoid.{0} (ZMod p) :=
  fun (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_1340 p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1451 :
    (p : Nat) → Fact (Nat.Prime p) → Semiring.{0} (ZMod p) :=
  fun (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_1342 p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1454 :
    (p : Nat) → Fact (Nat.Prime p) → (I : Type) → Fintype.{0} I → (I → ZMod p) → ZMod p :=
  fun (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (I : Type) (fin : Fintype.{0} I) ↦ ec73929_6895_1_1359 p ec_h0 I fin

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1542 :
    (p : Nat) → Fact (Nat.Prime p) → AddCommMonoid.{0} (ZMod p) :=
  fun (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_1443 p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1545 :
    (p : Nat) → Fact (Nat.Prime p) → Semiring.{0} (ZMod p) :=
  fun (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_1451 p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1557 :
    (p : Nat) → Fact (Nat.Prime p) → (I : Type) → Fintype.{0} I → (I → ZMod p) → ZMod p :=
  fun (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (I : Type) (fin : Fintype.{0} I) ↦ ec73929_6895_1_1454 p ec_h0 I fin

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1692 :
    (p : Nat) → Fact (Nat.Prime p) → Semiring.{0} (ZMod p) :=
  fun (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_1545 p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1764 :
    (p : Nat) → Fact (Nat.Prime p) → Semiring.{0} (ZMod p) :=
  fun (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_1692 p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1831 :
    (p : Nat) → Fact (Nat.Prime p) → Semiring.{0} (ZMod p) :=
  fun (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_1764 p ec_h0

end Augmented

end OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_TransportParameters
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatMstar _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatN _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatN_1 _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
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

namespace Setup

variable {P} (C : Setup P)

@[reducible] noncomputable def ec74239_3176_1_903 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 388212548) ec74239_3176_1_327 (ec74239_3176_1_884 P)

@[reducible] noncomputable def ec74239_3176_1_919 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 63759253825652) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 63759253825652) ec74239_3176_1_316) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 63759253825652) ec74239_3176_1_316 (ec74239_3176_1_61 P) (ec74239_3176_1_899 P)

@[reducible] noncomputable def ec74239_3176_1_921 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6788401819125114995984) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6788401819125114995984) ec74239_3176_1_298) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6788401819125114995984) ec74239_3176_1_298 (ec74239_3176_1_559 P C) (ec74239_3176_1_857 P C)

@[reducible] noncomputable def ec74239_3176_1_932 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 63759253825652) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 63759253825652) ec74239_3176_1_333) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 63759253825652) ec74239_3176_1_333 ec74239_3176_1_43 (ec74239_3176_1_919 P)

@[reducible] noncomputable def ec74239_3176_1_942 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6788401819125114995984) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6788401819125114995984) ec74239_3176_1_318) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6788401819125114995984) ec74239_3176_1_318 (ec74239_3176_1_484 P) (ec74239_3176_1_921 P C)

@[reducible] noncomputable def ec74239_3176_1_951 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6788401819125114995984) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6788401819125114995984) ec74239_3176_1_334) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6788401819125114995984) ec74239_3176_1_334 (ec74239_3176_1_159 P) (ec74239_3176_1_942 P C)

@[reducible] noncomputable def ec74239_3176_1_955 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 63759253825652) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 63759253825652) ec74239_3176_1_342) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 63759253825652) ec74239_3176_1_342 (ec74239_3176_1_614 P C) (ec74239_3176_1_932 P)

@[reducible] noncomputable def ec74239_3176_1_958 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6788401819125114995984) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6788401819125114995984) ec74239_3176_1_344) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6788401819125114995984) ec74239_3176_1_344 (ec74239_3176_1_40 P) (ec74239_3176_1_951 P C)

@[reducible] noncomputable def ec74239_3176_1_963 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6788401819125114995984) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6788401819125114995984) ec74239_3176_1_356) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6788401819125114995984) ec74239_3176_1_356 (ec74239_3176_1_419 P) (ec74239_3176_1_958 P C)

@[reducible] noncomputable def ec74239_3176_1_964 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 63759253825652) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 63759253825652) ec74239_3176_1_365) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 63759253825652) ec74239_3176_1_365 (ec74239_3176_1_528 P) (ec74239_3176_1_955 P C)

@[reducible] noncomputable def ec74239_3176_1_970 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6788401819125114995984) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6788401819125114995984) ec74239_3176_1_378) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6788401819125114995984) ec74239_3176_1_378 (ec74239_3176_1_73 P) (ec74239_3176_1_963 P C)

@[reducible] noncomputable def ec74239_3176_1_971 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 63759253825652) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 63759253825652) ec74239_3176_1_377) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 63759253825652) ec74239_3176_1_377 (ec74239_3176_1_132 P C) (ec74239_3176_1_964 P C)

@[reducible] noncomputable def ec74239_3176_1_975 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6788401819125114995984) ec74239_3176_1_386 (ec74239_3176_1_970 P C)

@[reducible] noncomputable def ec74239_3176_1_994 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 63759253825652) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 63759253825652) ec74239_3176_1_390) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 63759253825652) ec74239_3176_1_390 (ec74239_3176_1_749 P C) (ec74239_3176_1_971 P C)

@[reducible] noncomputable def ec74239_3176_1_997 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 63759253825652) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 63759253825652) ec74239_3176_1_408) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 63759253825652) ec74239_3176_1_408 (ec74239_3176_1_640 P C) (ec74239_3176_1_994 P C)

@[reducible] noncomputable def ec74239_3176_1_999 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 63759253825652) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 63759253825652) ec74239_3176_1_422) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 63759253825652) ec74239_3176_1_422 (ec74239_3176_1_441 P) (ec74239_3176_1_997 P C)

@[reducible] noncomputable def ec74239_3176_1_1003 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 63759253825652) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 63759253825652) ec74239_3176_1_448) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 63759253825652) ec74239_3176_1_448 (ec74239_3176_1_559 P C) (ec74239_3176_1_999 P C)

@[reducible] noncomputable def ec74239_3176_1_1005 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 63759253825652) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 63759253825652) ec74239_3176_1_455) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 63759253825652) ec74239_3176_1_455 (ec74239_3176_1_484 P) (ec74239_3176_1_1003 P C)

@[reducible] noncomputable def ec74239_3176_1_1008 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 63759253825652) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 63759253825652) ec74239_3176_1_473) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 63759253825652) ec74239_3176_1_473 (ec74239_3176_1_121 P) (ec74239_3176_1_1005 P C)

@[reducible] noncomputable def ec74239_3176_1_1010 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 63759253825652) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 63759253825652) ec74239_3176_1_479) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 63759253825652) ec74239_3176_1_479 (ec74239_3176_1_313 P) (ec74239_3176_1_1008 P C)

@[reducible] noncomputable def ec74239_3176_1_1011 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 63759253825652) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 63759253825652) ec74239_3176_1_504) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 63759253825652) ec74239_3176_1_504 (ec74239_3176_1_503 P C) (ec74239_3176_1_1010 P C)

@[reducible] noncomputable def ec74239_3176_1_1015 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 63759253825652) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 63759253825652) ec74239_3176_1_511) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 63759253825652) ec74239_3176_1_511 (ec74239_3176_1_416 P) (ec74239_3176_1_1011 P C)

@[reducible] noncomputable def ec74239_3176_1_1022 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 63759253825652) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 63759253825652) ec74239_3176_1_524) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 63759253825652) ec74239_3176_1_524 (ec74239_3176_1_419 P) (ec74239_3176_1_1015 P C)

@[reducible] noncomputable def ec74239_3176_1_1023 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 63759253825652) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 63759253825652) ec74239_3176_1_530) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 63759253825652) ec74239_3176_1_530 (ec74239_3176_1_40 P) (ec74239_3176_1_1022 P C)

@[reducible] noncomputable def ec74239_3176_1_1025 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 63759253825652) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 63759253825652) ec74239_3176_1_538) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 63759253825652) ec74239_3176_1_538 (ec74239_3176_1_343 P) (ec74239_3176_1_1023 P C)

@[reducible] noncomputable def ec74239_3176_1_1027 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 63759253825652) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 63759253825652) ec74239_3176_1_548) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 63759253825652) ec74239_3176_1_548 (ec74239_3176_1_328 P) (ec74239_3176_1_1025 P C)

@[reducible] noncomputable def ec74239_3176_1_1029 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 63759253825652) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 63759253825652) ec74239_3176_1_582) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 63759253825652) ec74239_3176_1_582 (ec74239_3176_1_285 P C) (ec74239_3176_1_1027 P C)

@[reducible] noncomputable def ec74239_3176_1_1031 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 63759253825652) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 63759253825652) ec74239_3176_1_592) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 63759253825652) ec74239_3176_1_592 (ec74239_3176_1_140 P) (ec74239_3176_1_1029 P C)

@[reducible] noncomputable def ec74239_3176_1_1033 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 63759253825652) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 63759253825652) ec74239_3176_1_601) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 63759253825652) ec74239_3176_1_601 ec74239_3176_1_45 (ec74239_3176_1_1031 P C)

@[reducible] noncomputable def ec74239_3176_1_1035 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 63759253825652) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 63759253825652) ec74239_3176_1_610) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 63759253825652) ec74239_3176_1_610 (ec74239_3176_1_395 P) (ec74239_3176_1_1033 P C)

@[reducible] noncomputable def ec74239_3176_1_1036 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 63759253825652) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 63759253825652) ec74239_3176_1_620) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 63759253825652) ec74239_3176_1_620 (ec74239_3176_1_324 P) (ec74239_3176_1_1035 P C)

@[reducible] noncomputable def ec74239_3176_1_1037 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 63759253825652) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 63759253825652) ec74239_3176_1_628) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 63759253825652) ec74239_3176_1_628 (ec74239_3176_1_308 P) (ec74239_3176_1_1036 P C)

@[reducible] noncomputable def ec74239_3176_1_1039 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 63759253825652) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 63759253825652) ec74239_3176_1_637) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 63759253825652) ec74239_3176_1_637 (ec74239_3176_1_142 P C) (ec74239_3176_1_1037 P C)

@[reducible] noncomputable def ec74239_3176_1_1041 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 63759253825652) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 63759253825652) ec74239_3176_1_643) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 63759253825652) ec74239_3176_1_643 ec74239_3176_1_44 (ec74239_3176_1_1039 P C)

@[reducible] noncomputable def ec74239_3176_1_1043 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 63759253825652) ec74239_3176_1_647 (ec74239_3176_1_1041 P C)

@[reducible] noncomputable def ec74239_3176_1_1475 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_542 P C

@[reducible] noncomputable def ec74239_3176_1_1477 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_375 P C

@[reducible] noncomputable def ec74239_3176_1_1479 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_54 P C

@[reducible] noncomputable def ec74239_3176_1_1508 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_746 P C

@[reducible] noncomputable def ec74239_3176_1_1511 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_604 P C

@[reducible] noncomputable def ec74239_3176_1_1513 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_542 P C

@[reducible] noncomputable def ec74239_3176_1_1514 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_81 P C

@[reducible] noncomputable def ec74239_3176_1_1525 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) → Decidable (@Eq.{1} (Fin (ec74239_3176_1_10 P)) i (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.star P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec74239_3176_1_107 P i

@[reducible] noncomputable def ec74239_3176_1_1526 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_274 P C

@[reducible] noncomputable def ec74239_3176_1_1527 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_485 P C

@[reducible] noncomputable def ec74239_3176_1_1528 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec74239_3176_1_42 P C i

@[reducible] noncomputable def ec74239_3176_1_1529 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec74239_3176_1_653 P C i

@[reducible] noncomputable def ec74239_3176_1_1530 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec74239_3176_1_569 P C i

end Setup

variable {P} {ι : Type} [Fintype ι]

/-- Simultaneous bounds on leakage and normalized height. -/
abbrev BoundedTransport (C : Setup P) (i : Label P) (x y : ι → Mask P) (R : Matrix ι ι ℤ) (d : ℝ) :=
  Good C.W x y R (d * C.rate i) d

variable {x y z : ι → Mask P} {R S : Matrix ι ι ℤ} {d e : ℝ} {C : Setup P} {i : Label P}

lemma s_min (P : ProbeParameters) : 1000 ≤ P.s :=
  (by norm_num : 1000 ≤ 10 ^ 6).trans P.s_lo

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_0 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.ABC.Scale.S (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P)

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_1 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) (nat_lit 1)

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_2 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1)

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_5 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (nat_lit 1)

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_6 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10725960) (nat_lit 1)

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_7 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278384729723054704558080) (nat_lit 1)

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_8 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) (nat_lit 1)

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_11 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Nat :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup.q P C

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_13 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 850232) (nat_lit 1)

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_14 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) (nat_lit 1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) (nat_lit 1)

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_16 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (nat_lit 1)

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_17 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) (nat_lit 1)

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_20 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 55670000) (nat_lit 1)

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_21 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) (nat_lit 1)

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_22 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4531024) (nat_lit 1)

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_24 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_30 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec74239_5041_1_0 P)

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_31 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec74239_5041_1_5

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_34 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) ec74239_5041_1_8

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_35 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) ec74239_5041_1_17

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_36 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) ec74239_5041_1_2

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_37 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 850232) ec74239_5041_1_13

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_38 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) ec74239_5041_1_21

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_41 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) ec74239_5041_1_1

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_42 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 55670000) ec74239_5041_1_20

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_43 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10725960) ec74239_5041_1_6

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_44 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) ec74239_5041_1_16

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_45 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4531024) ec74239_5041_1_22

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_46 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) ec74239_5041_1_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) ec74239_5041_1_1) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) ec74239_5041_1_1

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_47 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_5041_1_15 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_48 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278384729723054704558080) ec74239_5041_1_7

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_51 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_5041_1_15 (ec74239_5041_1_11 P C)

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_62 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) ec74239_5041_1_41

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_63 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) ec74239_5041_1_41 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) ec74239_5041_1_41) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) ec74239_5041_1_41

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_66 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4531024) ec74239_5041_1_45

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_67 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 850232) ec74239_5041_1_37

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_69 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) ec74239_5041_1_35

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_71 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec74239_5041_1_47 P)

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_73 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (ec74239_5041_1_30 P)

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_75 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec74239_5041_1_31

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_76 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) ec74239_5041_1_34

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_77 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 300) (ec74239_5041_1_30 P)

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_78 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10725960) ec74239_5041_1_43

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_79 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278384729723054704558080) ec74239_5041_1_48

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_80 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 55670000) ec74239_5041_1_42

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_86 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec74239_5041_1_51 P C)

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_103 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (ec74239_5041_1_71 P)

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_111 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real → Nat :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ @Fintype.card.{0} (OAI.NumberTheory.ABC.Transport.Box (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) L) (@OAI.NumberTheory.ABC.Transport.Box.instFintype (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) L)

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_118 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278384729723054704558080) ec74239_5041_1_79

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_123 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 55670000) ec74239_5041_1_80

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_124 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec74239_5041_1_75

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_126 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) ec74239_5041_1_62 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec74239_5041_1_62

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_130 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10725960) ec74239_5041_1_78

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_143 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 850232) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 850232) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 850232) (nat_lit 1) ec74239_5041_1_49 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 850232))

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_145 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 55670000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 55670000) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 55670000) (nat_lit 1) ec74239_5041_1_49 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 55670000))

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_146 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) (nat_lit 1) ec74239_5041_1_49 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680))

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_151 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4835703278384729723054704558080) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278384729723054704558080) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4835703278384729723054704558080) (nat_lit 1) ec74239_5041_1_49 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4835703278384729723054704558080))

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_153 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) (nat_lit 1) ec74239_5041_1_49 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1076))

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_158 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10725960) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10725960) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 10725960) (nat_lit 1) ec74239_5041_1_49 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 10725960))

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_159 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278384729723054704558080) ec74239_5041_1_118

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_161 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4531024) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4531024) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4531024) (nat_lit 1) ec74239_5041_1_49 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4531024))

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_164 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) (nat_lit 1)) :=
  ec74239_5041_1_14 ec74239_5041_1_49 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16124))

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_167 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) (nat_lit 1) ec74239_5041_1_49 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 503944))

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_170 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (nat_lit 1) ec74239_5041_1_49 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004))

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_176 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_5041_1_14 (ec74239_5041_1_71 P) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16124))

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_179 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec74239_5041_1_15 (ec74239_5041_1_111 P L)

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_190 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278384729723054704558080) ec74239_5041_1_159

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_207 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec74239_5041_1_179 P L)

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_223 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278384729723054704558080) ec74239_5041_1_190

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_230 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec74239_5041_1_207 P L)

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_236 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278384729723054704558080) ec74239_5041_1_223

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_245 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278384729723054704558080) ec74239_5041_1_236

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_246 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_5041_1_177 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) ec74239_5041_1_40

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_248 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) ec74239_5041_1_8) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) ec74239_5041_1_8 ec74239_5041_1_25 ec74239_5041_1_153

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_250 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ Real.exp (ec74239_5041_1_246 P)

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_251 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_5041_1_177 (ec74239_5041_1_0 P) ec74239_5041_1_32

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_252 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 850232) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 850232) ec74239_5041_1_13) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 850232) ec74239_5041_1_13 ec74239_5041_1_29 ec74239_5041_1_143

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_253 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 55670000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 55670000) ec74239_5041_1_20) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 55670000) ec74239_5041_1_20 ec74239_5041_1_25 ec74239_5041_1_145

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_257 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec74239_5041_1_246 P)

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_258 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278384729723054704558080) ec74239_5041_1_245

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_260 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_5041_1_177 (ec74239_5041_1_47 P) ec74239_5041_1_33

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_261 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec74239_5041_1_251 P)

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_262 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec74239_5041_1_250 P)

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_263 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) ec74239_5041_1_1) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_5041_1_46 (ec74239_5041_1_71 P) ec74239_5041_1_164

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_264 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) ec74239_5041_1_1) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_5041_1_46 ec74239_5041_1_49 (ec74239_5041_1_176 P)

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_266 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278384729723054704558080) ec74239_5041_1_258

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_269 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4835703278384729723054704558080) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278384729723054704558080) ec74239_5041_1_7) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4835703278384729723054704558080) ec74239_5041_1_7 (ec74239_5041_1_71 P) ec74239_5041_1_151

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_272 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec74239_5041_1_260 P)

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_273 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64) (ec74239_5041_1_261 P)

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_277 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278384729723054704558080) ec74239_5041_1_266

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_284 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278384729723054704558080) ec74239_5041_1_277

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_290 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) (nat_lit 1) (ec74239_5041_1_262 P) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16))

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_295 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_5041_1_70 ec74239_5041_1_244 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_303 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ Real.exp (ec74239_5041_1_295 P)

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_304 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278384729723054704558080) ec74239_5041_1_284

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_312 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278384729723054704558080) ec74239_5041_1_304

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_313 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec74239_5041_1_303 P)

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_314 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 850232) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 850232) ec74239_5041_1_37) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 850232) ec74239_5041_1_37 ec74239_5041_1_26 ec74239_5041_1_252

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_315 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 55670000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 55670000) ec74239_5041_1_42) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 55670000) ec74239_5041_1_42 ec74239_5041_1_27 ec74239_5041_1_253

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_323 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278384729723054704558080) ec74239_5041_1_312

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_325 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4835703278384729723054704558080) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278384729723054704558080) ec74239_5041_1_48) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4835703278384729723054704558080) ec74239_5041_1_48 ec74239_5041_1_25 (ec74239_5041_1_269 P)

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_326 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) ec74239_5041_1_41) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_5041_1_63 (ec74239_5041_1_30 P) (ec74239_5041_1_263 P)

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_327 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278384729723054704558080) ec74239_5041_1_323

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_330 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) ec74239_5041_1_17) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) ec74239_5041_1_17 ec74239_5041_1_256 ec74239_5041_1_167

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_331 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278384729723054704558080) ec74239_5041_1_327

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_332 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) ec74239_5041_1_21) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) ec74239_5041_1_21 ec74239_5041_1_256 ec74239_5041_1_146

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_333 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10725960) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10725960) ec74239_5041_1_6) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 10725960) ec74239_5041_1_6 (ec74239_5041_1_261 P) ec74239_5041_1_158

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_334 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4531024) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4531024) ec74239_5041_1_22) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4531024) ec74239_5041_1_22 (ec74239_5041_1_261 P) ec74239_5041_1_161

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_339 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 850232) ec74239_5041_1_67 ec74239_5041_1_314

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_343 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec74239_5041_1_5) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) ec74239_5041_1_5 (ec74239_5041_1_86 P C) (ec74239_5041_1_290 P)

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_350 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) ec74239_5041_1_2) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) ec74239_5041_1_2 ec74239_5041_1_280 ec74239_5041_1_170

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_357 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) ec74239_5041_1_1) :=
  ec74239_5041_1_46 ec74239_5041_1_292 ec74239_5041_1_164

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_360 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_5041_1_126 (ec74239_5041_1_326 P)

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_365 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 55670000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 55670000) ec74239_5041_1_80) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 55670000) ec74239_5041_1_80 ec74239_5041_1_29 ec74239_5041_1_315

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_366 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec74239_5041_1_38 ec74239_5041_1_332

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_381 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) ec74239_5041_1_35) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) ec74239_5041_1_35 ec74239_5041_1_26 ec74239_5041_1_330

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_382 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_5041_1_70 ec74239_5041_1_240 (ec74239_5041_1_260 P)

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_385 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000004) ec74239_5041_1_36 ec74239_5041_1_350

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_387 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) ec74239_5041_1_34) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) ec74239_5041_1_34 ec74239_5041_1_256 ec74239_5041_1_248

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_392 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec74239_5041_1_382 P)

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_393 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4531024) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4531024) ec74239_5041_1_45) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4531024) ec74239_5041_1_45 (ec74239_5041_1_30 P) (ec74239_5041_1_334 P)

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_398 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) (nat_lit 1) (ec74239_5041_1_382 P) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20))

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_401 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10725960) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10725960) ec74239_5041_1_43) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 10725960) ec74239_5041_1_43 ec74239_5041_1_93 (ec74239_5041_1_333 P)

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_404 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) ec74239_5041_1_41) :=
  ec74239_5041_1_63 ec74239_5041_1_27 ec74239_5041_1_357

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_408 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 55670000) ec74239_5041_1_123 ec74239_5041_1_365

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_414 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec74239_5041_1_70 (ec74239_5041_1_382 P) L

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_421 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) ec74239_5041_1_41) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_5041_1_63 ec74239_5041_1_292 (ec74239_5041_1_264 P)

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_424 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 503944) ec74239_5041_1_69 ec74239_5041_1_381

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_431 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1076) ec74239_5041_1_76 ec74239_5041_1_387

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_438 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec74239_5041_1_414 P L)

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_445 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4531024) ec74239_5041_1_66 (ec74239_5041_1_393 P)

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_459 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  ec74239_5041_1_126 ec74239_5041_1_404

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_460 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4835703278384729723054704558080) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278384729723054704558080) ec74239_5041_1_79) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4835703278384729723054704558080) ec74239_5041_1_79 ec74239_5041_1_256 (ec74239_5041_1_325 P)

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_467 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_5041_1_126 (ec74239_5041_1_421 P)

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_470 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec74239_5041_1_31) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) ec74239_5041_1_31 (ec74239_5041_1_246 P) (ec74239_5041_1_343 P C)

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_483 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) ec74239_5041_1_16) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) ec74239_5041_1_16 (ec74239_5041_1_260 P) (ec74239_5041_1_398 P)

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_484 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10725960) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10725960) ec74239_5041_1_78) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 10725960) ec74239_5041_1_78 ec74239_5041_1_256 (ec74239_5041_1_401 P)

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_485 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec74239_5041_1_44 (ec74239_5041_1_483 P)

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_491 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec74239_5041_1_75) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (L : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) ec74239_5041_1_75 (ec74239_5041_1_207 P L) (ec74239_5041_1_470 P C)

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_494 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4835703278384729723054704558080) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278384729723054704558080) ec74239_5041_1_118) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4835703278384729723054704558080) ec74239_5041_1_118 (ec74239_5041_1_230 P L) (ec74239_5041_1_460 P)

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_499 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 10725960) ec74239_5041_1_130 (ec74239_5041_1_484 P)

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_511 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (L : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec74239_5041_1_124 (ec74239_5041_1_491 P C L)

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_536 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4835703278384729723054704558080) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278384729723054704558080) ec74239_5041_1_159) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4835703278384729723054704558080) ec74239_5041_1_159 (ec74239_5041_1_251 P) (ec74239_5041_1_494 P L)

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_544 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4835703278384729723054704558080) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278384729723054704558080) ec74239_5041_1_190) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4835703278384729723054704558080) ec74239_5041_1_190 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (ec74239_5041_1_536 P L)

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_554 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4835703278384729723054704558080) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278384729723054704558080) ec74239_5041_1_223) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4835703278384729723054704558080) ec74239_5041_1_223 (ec74239_5041_1_261 P) (ec74239_5041_1_544 P L)

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_561 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4835703278384729723054704558080) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278384729723054704558080) ec74239_5041_1_236) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4835703278384729723054704558080) ec74239_5041_1_236 (ec74239_5041_1_30 P) (ec74239_5041_1_554 P L)

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_572 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4835703278384729723054704558080) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278384729723054704558080) ec74239_5041_1_245) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4835703278384729723054704558080) ec74239_5041_1_245 (ec74239_5041_1_313 P) (ec74239_5041_1_561 P L)

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_579 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4835703278384729723054704558080) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278384729723054704558080) ec74239_5041_1_258) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4835703278384729723054704558080) ec74239_5041_1_258 (ec74239_5041_1_295 P) (ec74239_5041_1_572 P L)

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_586 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4835703278384729723054704558080) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278384729723054704558080) ec74239_5041_1_266) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4835703278384729723054704558080) ec74239_5041_1_266 (ec74239_5041_1_438 P L) (ec74239_5041_1_579 P L)

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_590 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4835703278384729723054704558080) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278384729723054704558080) ec74239_5041_1_277) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4835703278384729723054704558080) ec74239_5041_1_277 (ec74239_5041_1_392 P) (ec74239_5041_1_586 P L)

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_591 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4835703278384729723054704558080) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278384729723054704558080) ec74239_5041_1_284) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4835703278384729723054704558080) ec74239_5041_1_284 (ec74239_5041_1_10 L) (ec74239_5041_1_590 P L)

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_593 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4835703278384729723054704558080) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278384729723054704558080) ec74239_5041_1_304) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4835703278384729723054704558080) ec74239_5041_1_304 (ec74239_5041_1_257 P) (ec74239_5041_1_591 P L)

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_594 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4835703278384729723054704558080) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278384729723054704558080) ec74239_5041_1_312) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4835703278384729723054704558080) ec74239_5041_1_312 (ec74239_5041_1_24 P) (ec74239_5041_1_593 P L)

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_599 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4835703278384729723054704558080) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278384729723054704558080) ec74239_5041_1_323) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4835703278384729723054704558080) ec74239_5041_1_323 (ec74239_5041_1_272 P) (ec74239_5041_1_594 P L)

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_600 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4835703278384729723054704558080) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278384729723054704558080) ec74239_5041_1_327) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4835703278384729723054704558080) ec74239_5041_1_327 ec74239_5041_1_28 (ec74239_5041_1_599 P L)

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_602 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4835703278384729723054704558080) ec74239_5041_1_331 (ec74239_5041_1_600 P L)

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_782 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec74239_5041_1_5) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_5041_1_343 P C

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_783 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_5041_1_86 P C

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_784 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec74239_5041_1_414 P L

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_785 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec74239_5041_1_207 P L

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_787 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec74239_5041_1_31) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_5041_1_470 P C

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_788 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_5041_1_51 P C

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_793 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (L : Real) ↦ ec74239_5041_1_511 P C L

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_TransportFamilies
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Congruent families of transport matrices

Each helper matrix must agree with the target modulo `C.modulus i`.
The leakage bound is common to all labels. The height allowance
scales with the rate at each label.

These conditions are preserved by composition, reindexing, forming
block diagonal matrices and translating the masks on the left.
-/

section

noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
open OAI.NumberTheory.ABC.Transport OAI.NumberTheory.ABC.Decoder

variable {P : ProbeParameters} {ι κ : Type} [Fintype ι] [Fintype κ] {C : Setup P}

/-- Transport between concrete lists, in all scenarios with congruences. -/
def CongruentTransport (C : Setup P) (x y : Label P → ι → Mask P) (l : ℝ) : Prop :=
  ∃ R : Label P → Matrix ι ι ℤ, (∀ i, BoundedTransport C i (x i) (y i) (R i) l) ∧
    ∀ i, red (C.modulus i) (R i) = red (C.modulus i) (R P.star)

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_FoldableTransport
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Simultaneous transport between encoded lists

Each label has a mask encoding with an extra index for padding. A list
indexed by `ι` gives an encoded list indexed by `ι × B`, where `B` indexes
the padding. We require congruent transports in both directions even
after arbitrary left translation of the input lists before encoding.
The construction is compatible with independent transports on blocks.
-/

section

noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
open OAI.NumberTheory.ABC.Transport OAI.NumberTheory.ABC.Decoder

variable {P : ProbeParameters} {B ι κ : Type} [Fintype ι] [Fintype κ] [Fintype B]
  {C : Setup P} {f : Label P → Mask P → B → Mask P}
  {x y z : ι → Mask P} {l l' : ℝ}

/-- Encode a list by sending each of its entries to a block in each scenario. -/
def encode (f : Label P → Mask P → B → Mask P) (u : Mask P) (x : ι → Mask P) :
    Label P → ι × B → Mask P :=
  fun i jb => f i (u * x jb.1) jb.2

/-- Transports both ways in all scenarios and after
arbitrary left multiplication before encoding. -/
structure FoldableTransport (C : Setup P)
    (f : Label P → Mask P → B → Mask P) (x y : ι → Mask P) (l : ℝ) : Prop where
  forward (u : Mask P) : CongruentTransport C (encode f u x) (encode f u y) l
  backward (u : Mask P) : CongruentTransport C (encode f u y) (encode f u x) l

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_IdentityCongruences
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Transports reducing to the identity

The transport calculus of `ABC.Effective.Fold.IdTrip` applies with
modulus `C.modulus a` and height allowance `e * C.rate a` at label `a`.
Conjugating a matrix by a matching permutation preserves its reduction
to the identity.
-/

section

namespace OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport

open OAI.NumberTheory.ABC Decoder Transport

variable {P : ProbeParameters} {ι κ : Type} [Fintype ι] [Fintype κ]

/-- Existence of transport reducing to the identity. -/
def IdentityTransport (C : Setup P) (a : Label P) (x y : ι → Mask P) (e : ℝ) : Prop :=
  ABC.Effective.Fold.IdTrip C.W (C.modulus a) x y (e * C.rate a) e

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_TransportPadding
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Padding for congruence correction

At a helper the coordinates of a mask can be reduced modulo `ℓ^s`.
Given two small masks `x` and `y` with the same reduction, `Pad.repair`
transports the list of products `g * x` to the list of products `g * y`,
where `g` ranges over the padding list. Its matrix reduces to the
identity at the required simulation precision.
-/

section
noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport

open ABC.Effective.Fold (Tiny reduceHom)
open OAI.NumberTheory.ABC Decoder Transport
open Real (exp log)

/-- Per-repair fee. -/
def delta (P : ProbeParameters) := exp (-P.X / 2)

variable {P : ProbeParameters}

/-- A repeated box list at log scale L serving as buffer. -/
structure Pad (C : Setup P) (L : ℝ) where
  I : Type
  [finite : Fintype I]
  [nonempty : Nonempty I]
  box : I → Box P.s L
  even : EvenFibers box
  card : Fintype.card I ≤ C.q ^ 3
  match_small {x : Mask P} : _root_.OAI.NumberTheory.ABC.Effective.Fold.Tiny (span P 380) x →
    Match (fun i => (box i).val) (fun i => (box i).val * x) (delta P)
  repair (i : Label P) (hi : i ≠ P.star) {x y : Mask P} :
    _root_.OAI.NumberTheory.ABC.Effective.Fold.Tiny (span P 380) x → _root_.OAI.NumberTheory.ABC.Effective.Fold.Tiny (span P 380) y →
    reduceHom P.s (P.prime i) x = reduceHom P.s (P.prime i) y →
    IdentityTransport C i (fun j => (box j).val * x) (fun j => (box j).val * y) (delta P)

attribute [instance] Pad.finite Pad.nonempty

/-- The repeated mask list. -/
abbrev Pad.mask {C : Setup P} {L : ℝ} (b : Pad C L)
    (i : b.I) : Mask P :=
  (b.box i).val

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_SmallMasks
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatMstar _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatN _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatN_1 _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Small representatives of integral masks

At a helper the least residues modulo `ℓ^s` and the entries of
masks in the initial box are bounded by `exp (span P 385)`.
-/

section

namespace OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport

open ABC.Effective.Fold (Tiny reduce)
open OAI.NumberTheory.ABC Decoder Transport
open Real (exp log)

variable (P : ProbeParameters)

@[reducible] noncomputable def ec98142_758_1_1 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) → Nat :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.ABC.Decoder.Root.step (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)

@[reducible] noncomputable def ec98142_758_1_5 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2040296469844) (nat_lit 1)

@[reducible] noncomputable def ec98142_758_1_6 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1)

@[reducible] noncomputable def ec98142_758_1_9 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.ABC.Scale.S (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P)

@[reducible] noncomputable def ec98142_758_1_16 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 385) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)

@[reducible] noncomputable def ec98142_758_1_20 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)

@[reducible] noncomputable def ec98142_758_1_23 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec98142_758_1_0 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)

@[reducible] noncomputable def ec98142_758_1_25 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec98142_758_1_9 P)

@[reducible] noncomputable def ec98142_758_1_26 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2040296469844) ec98142_758_1_5

@[reducible] noncomputable def ec98142_758_1_33 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2040296469844) ec98142_758_1_26

@[reducible] noncomputable def ec98142_758_1_36 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec98142_758_1_23 P)

@[reducible] noncomputable def ec98142_758_1_41 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2040296469844) ec98142_758_1_33

@[reducible] noncomputable def ec98142_758_1_42 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (nat_lit 1) ec98142_758_1_28 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004))

@[reducible] noncomputable def ec98142_758_1_43 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2040296469844) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2040296469844) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2040296469844) (nat_lit 1) ec98142_758_1_28 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2040296469844))

@[reducible] noncomputable def ec98142_758_1_44 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2040296469844) ec98142_758_1_41

@[reducible] noncomputable def ec98142_758_1_46 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2040296469844) ec98142_758_1_44

@[reducible] noncomputable def ec98142_758_1_47 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2040296469844) ec98142_758_1_46

@[reducible] noncomputable def ec98142_758_1_48 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2040296469844) ec98142_758_1_47

@[reducible] noncomputable def ec98142_758_1_51 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2040296469844) ec98142_758_1_48

@[reducible] noncomputable def ec98142_758_1_53 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec98142_758_1_9 P) ec98142_758_1_27

@[reducible] noncomputable def ec98142_758_1_54 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.span P ec98142_758_1_50

@[reducible] noncomputable def ec98142_758_1_55 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.span P ec98142_758_1_49

@[reducible] noncomputable def ec98142_758_1_57 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2040296469844) ec98142_758_1_51

@[reducible] noncomputable def ec98142_758_1_61 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ Real.exp (ec98142_758_1_55 P)

@[reducible] noncomputable def ec98142_758_1_62 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec98142_758_1_53 P)

@[reducible] noncomputable def ec98142_758_1_64 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2040296469844) ec98142_758_1_57

@[reducible] noncomputable def ec98142_758_1_65 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2040296469844) ec98142_758_1_64

@[reducible] noncomputable def ec98142_758_1_67 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.ABC.Transport.Box (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.span P (@OfNat.ofNat.{0} Real (nat_lit 387) (@instOfNatAtLeastTwo.{0} Real (nat_lit 387) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 386) (instOfNatNat (nat_lit 386))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 385) (instOfNatNat (nat_lit 385)))))))) → @OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : OAI.NumberTheory.ABC.Transport.Box (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.span P (@OfNat.ofNat.{0} Real (nat_lit 387) (@instOfNatAtLeastTwo.{0} Real (nat_lit 387) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 386) (instOfNatNat (nat_lit 386))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 385) (instOfNatNat (nat_lit 385))))))))) ↦ @OAI.NumberTheory.ABC.Transport.Box.val (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ec98142_758_1_54 P) x

@[reducible] noncomputable def ec98142_758_1_69 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2040296469844) ec98142_758_1_65

@[reducible] noncomputable def ec98142_758_1_71 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec98142_758_1_35 (@OfNat.ofNat.{0} Real (nat_lit 10000) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10000) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9999) (instOfNatNat (nat_lit 9999))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 9998) (instOfNatNat (nat_lit 9998))))))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)

@[reducible] noncomputable def ec98142_758_1_72 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2040296469844) ec98142_758_1_69

@[reducible] noncomputable def ec98142_758_1_74 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec98142_758_1_35 ec98142_758_1_58 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)

@[reducible] noncomputable def ec98142_758_1_75 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec98142_758_1_35 ec98142_758_1_59 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)

@[reducible] noncomputable def ec98142_758_1_77 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ Real.exp (ec98142_758_1_74 P)

@[reducible] noncomputable def ec98142_758_1_78 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ Real.exp (ec98142_758_1_75 P)

@[reducible] noncomputable def ec98142_758_1_81 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec98142_758_1_78 P)

@[reducible] noncomputable def ec98142_758_1_82 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec98142_758_1_77 P)

@[reducible] noncomputable def ec98142_758_1_86 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2040296469844) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2040296469844) ec98142_758_1_5) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2040296469844) ec98142_758_1_5 ec98142_758_1_56 ec98142_758_1_43

@[reducible] noncomputable def ec98142_758_1_89 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec98142_758_1_35 (ec98142_758_1_78 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)

@[reducible] noncomputable def ec98142_758_1_90 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec98142_758_1_35 (ec98142_758_1_77 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)

@[reducible] noncomputable def ec98142_758_1_91 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) ec98142_758_1_6) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) ec98142_758_1_6 ec98142_758_1_66 ec98142_758_1_42

@[reducible] noncomputable def ec98142_758_1_94 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec98142_758_1_90 P)

@[reducible] noncomputable def ec98142_758_1_95 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec98142_758_1_89 P)

@[reducible] noncomputable def ec98142_758_1_109 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2040296469844) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2040296469844) ec98142_758_1_26) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2040296469844) ec98142_758_1_26 ec98142_758_1_17 ec98142_758_1_86

@[reducible] noncomputable def ec98142_758_1_149 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2040296469844) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2040296469844) ec98142_758_1_33) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2040296469844) ec98142_758_1_33 (ec98142_758_1_53 P) ec98142_758_1_109

@[reducible] noncomputable def ec98142_758_1_160 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2040296469844) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2040296469844) ec98142_758_1_41) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2040296469844) ec98142_758_1_41 ec98142_758_1_19 (ec98142_758_1_149 P)

@[reducible] noncomputable def ec98142_758_1_166 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2040296469844) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2040296469844) ec98142_758_1_44) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2040296469844) ec98142_758_1_44 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (ec98142_758_1_160 P)

@[reducible] noncomputable def ec98142_758_1_174 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2040296469844) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2040296469844) ec98142_758_1_46) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2040296469844) ec98142_758_1_46 ec98142_758_1_14 (ec98142_758_1_166 P)

@[reducible] noncomputable def ec98142_758_1_190 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2040296469844) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2040296469844) ec98142_758_1_47) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2040296469844) ec98142_758_1_47 ec98142_758_1_18 (ec98142_758_1_174 P)

@[reducible] noncomputable def ec98142_758_1_206 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2040296469844) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2040296469844) ec98142_758_1_48) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2040296469844) ec98142_758_1_48 (ec98142_758_1_62 P) (ec98142_758_1_190 P)

@[reducible] noncomputable def ec98142_758_1_210 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2040296469844) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2040296469844) ec98142_758_1_51) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2040296469844) ec98142_758_1_51 (ec98142_758_1_25 P) (ec98142_758_1_206 P)

@[reducible] noncomputable def ec98142_758_1_218 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2040296469844) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2040296469844) ec98142_758_1_57) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2040296469844) ec98142_758_1_57 (ec98142_758_1_94 P) (ec98142_758_1_210 P)

@[reducible] noncomputable def ec98142_758_1_222 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2040296469844) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2040296469844) ec98142_758_1_64) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2040296469844) ec98142_758_1_64 (ec98142_758_1_82 P) (ec98142_758_1_218 P)

@[reducible] noncomputable def ec98142_758_1_224 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2040296469844) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2040296469844) ec98142_758_1_65) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2040296469844) ec98142_758_1_65 (ec98142_758_1_20 P) (ec98142_758_1_222 P)

@[reducible] noncomputable def ec98142_758_1_237 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) → Nat :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) ↦ ec98142_758_1_1 P r

@[reducible] noncomputable def ec98142_758_1_238 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) ↦ ec98142_758_1_0 (ec98142_758_1_237 P r)

@[reducible] noncomputable def ec98142_758_1_239 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) → Real → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) ↦ ec98142_758_1_35 (ec98142_758_1_238 P r)

@[reducible] noncomputable def ec98142_758_1_240 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec98142_758_1_238 P r)

@[reducible] noncomputable def ec98142_758_1_241 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) ↦ ec98142_758_1_239 P r (ec98142_758_1_54 P)

@[reducible] noncomputable def ec98142_758_1_242 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) ↦ ec98142_758_1_239 P r (ec98142_758_1_89 P)

@[reducible] noncomputable def ec98142_758_1_243 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) ↦ Real.exp (ec98142_758_1_241 P r)

@[reducible] noncomputable def ec98142_758_1_244 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.ABC.Transport.Box (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.span P (@OfNat.ofNat.{0} Real (nat_lit 387) (@instOfNatAtLeastTwo.{0} Real (nat_lit 387) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 386) (instOfNatNat (nat_lit 386))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 385) (instOfNatNat (nat_lit 385)))))))) → OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) → Int :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : OAI.NumberTheory.ABC.Transport.Box (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.span P (@OfNat.ofNat.{0} Real (nat_lit 387) (@instOfNatAtLeastTwo.{0} Real (nat_lit 387) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 386) (instOfNatNat (nat_lit 386))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 385) (instOfNatNat (nat_lit 385))))))))) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) ↦ @OAI.NumberTheory.ABC.Decoder.entry.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing (ec98142_758_1_67 P x) r

@[reducible] noncomputable def ec98142_758_1_245 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec98142_758_1_242 P r)

@[reducible] noncomputable def ec98142_758_1_247 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.ABC.Transport.Box (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.span P (@OfNat.ofNat.{0} Real (nat_lit 387) (@instOfNatAtLeastTwo.{0} Real (nat_lit 387) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 386) (instOfNatNat (nat_lit 386))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 385) (instOfNatNat (nat_lit 385)))))))) → OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) → Nat :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : OAI.NumberTheory.ABC.Transport.Box (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.span P (@OfNat.ofNat.{0} Real (nat_lit 387) (@instOfNatAtLeastTwo.{0} Real (nat_lit 387) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 386) (instOfNatNat (nat_lit 386))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 385) (instOfNatNat (nat_lit 385))))))))) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) ↦ @Fin.val (@OAI.NumberTheory.ABC.Transport.boxWidth (ec98142_758_1_54 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) r) (@OAI.NumberTheory.ABC.Transport.Box.coord (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ec98142_758_1_54 P) x r)

@[reducible] noncomputable def ec98142_758_1_248 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2040296469844) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2040296469844) ec98142_758_1_69) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2040296469844) ec98142_758_1_69 (ec98142_758_1_245 P r) (ec98142_758_1_224 P)

@[reducible] noncomputable def ec98142_758_1_249 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.ABC.Transport.Box (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.span P (@OfNat.ofNat.{0} Real (nat_lit 387) (@instOfNatAtLeastTwo.{0} Real (nat_lit 387) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 386) (instOfNatNat (nat_lit 386))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 385) (instOfNatNat (nat_lit 385)))))))) → OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : OAI.NumberTheory.ABC.Transport.Box (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.span P (@OfNat.ofNat.{0} Real (nat_lit 387) (@instOfNatAtLeastTwo.{0} Real (nat_lit 387) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 386) (instOfNatNat (nat_lit 386))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 385) (instOfNatNat (nat_lit 385))))))))) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) ↦ ec98142_758_1_0 (ec98142_758_1_247 P x r)

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end


