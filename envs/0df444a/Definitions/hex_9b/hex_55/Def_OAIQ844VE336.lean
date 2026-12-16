-- Prove2me | Definitions.hex_9b.hex_55.Def_OAIQ844VE336
-- name    : OAIQ844VE336
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T20:39:40.895491+00:00
-- url     : https://prove2.me/theorems/9b55df69-8554-5a51-8c84-e18db86ccb41
-- title:
--   Definitions bundle OAIQ844VE336 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 107 declarations of OpenAI's Lean: 33 definitions and 74 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_4268_1_155`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_4268_1_165`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_4268_1_167`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_4268_1_174`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_4268_1_247`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_4268_1_92`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1073`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1075`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1140`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1317`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1375`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1406`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1413`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1449`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1497`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1579`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1637`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1664`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1692`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1768`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_2288`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_627`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_803`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_875`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_879`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_890`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_991`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec74239_1547_1_300`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec74239_1547_1_310`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec74239_1547_1_322`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec74239_1547_1_333`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec74239_1547_1_429`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec74239_1547_1_528`.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Jacobian_GluingCorrection`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/GluingCorrection.lean), [`EffectiveVojta_Jacobian_ShortRows`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/ShortRows.lean), [`EffectiveVojta_Obstruction_TransportParameters`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/TransportParameters.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE315`, `OAIQ844VE316`, `OAIQ844VE317`, `OAIQ844VE318`, `OAIQ844VE319` and `OAIQ844VE326` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE345`, `OAIQ844VE346`, `OAIQ844VE347`, `OAIQ844VE348`, `OAIQ844VE349` and `OAIQ844VE350`.
-- source:
--   OpenAI, Vojta's conjecture and strong Bombieri-Lang, OpenAI Math Release, December 11, 2026, https://github.com/openai/math (result family 383; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/NumberTheory at commit 0a7d702

import Lean
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Algebra.Group.Pointwise.Set.ListOfFn
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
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
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
import Mathlib.Analysis.RCLike.Extend
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Finsupp.Option
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.List.Nodup
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Real.Basic
import Mathlib.Data.Sym.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Perfect
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Gershgorin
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
import Mathlib.MeasureTheory.Group.GeometryOfNumbers
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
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
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.RingTheory.WittVector.Identities
import Mathlib.RingTheory.WittVector.Teichmuller
import Mathlib.RingTheory.WittVector.Truncated
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.GCongr
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_a1.hex_27.Def_OAIQ844VE315
import Definitions.hex_cc.hex_67.Def_OAIQ844VE316
import Definitions.hex_51.hex_40.Def_OAIQ844VE317
import Definitions.hex_ad.hex_49.Def_OAIQ844VE318
import Definitions.hex_3c.hex_2e.Def_OAIQ844VE319
import Definitions.hex_3e.hex_11.Def_OAIQ844VE326

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_GluingCorrection
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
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
@[reducible] noncomputable def ec73929_4268_1_92 :
    Nat :=
  Nat.mul (nat_lit 2) ec73929_4268_1_87

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4268_1_155 :
    Nat :=
  Nat.add ec73929_4268_1_84 ec73929_4268_1_94

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4268_1_165 :
    Nat :=
  Nat.add ec73929_4268_1_116 ec73929_4268_1_80

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4268_1_167 :
    Nat :=
  ec73929_4268_1_10 ec73929_4268_1_155

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4268_1_174 :
    Nat :=
  Nat.add ec73929_4268_1_104 ec73929_4268_1_92

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4268_1_247 :
    Nat :=
  Nat.add ec73929_4268_1_167 ec73929_4268_1_174

end

/-! ## Single correction -/

/-! ## Correcting -/

end Augmented

end OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_ShortRows
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Augmenting the seed label with short rows

Use all monomials up to the elimination degree bound to index the rows.
Adjoin the digit base `θ` and all row entries to the seed label. Each
monomial value is multiplied by the seed's auxiliary factor `b`, and
the congruences use the modulus `θ^L * d`.

We construct a target and small lifts satisfying these equations. The
bounds on row length give a degree saving relative to `θ^L * d` even
when `b` is large.
-/

noncomputable section
namespace OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation

open Real (exp log)
open Fintype (card)
open OAI.NumberTheory.Transcendence.PolyAction

/-! ## Setting -/

variable {A D κ H c B K : ℝ} (S : SeedData A D κ H c)

variable (g : Setup A D κ H c B K)

/-! ## Monomial estimates -/

include g

/-! ## Target -/

omit g in
@[reducible] noncomputable def ec27162_8072_1_627 :
    Nat :=
  ec27162_8072_1_561 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_8072_1_803 :
    Nat :=
  ec27162_8072_1_580 ec27162_8072_1_122

omit g in
@[reducible] noncomputable def ec27162_8072_1_875 :
    Nat :=
  ec27162_8072_1_561 ec27162_8072_1_122

omit g in
@[reducible] noncomputable def ec27162_8072_1_879 :
    Nat :=
  Nat.mul (nat_lit 5865) ec27162_8072_1_603

omit g in
@[reducible] noncomputable def ec27162_8072_1_890 :
    Nat :=
  ec27162_8072_1_371 ec27162_8072_1_188

omit g in
@[reducible] noncomputable def ec27162_8072_1_991 :
    Nat :=
  Nat.mul (nat_lit 65536) ec27162_8072_1_890

omit g in
@[reducible] noncomputable def ec27162_8072_1_1073 :
    Nat :=
  Nat.mul (nat_lit 160) ec27162_8072_1_1019

omit g in
@[reducible] noncomputable def ec27162_8072_1_1075 :
    Nat :=
  ec27162_8072_1_561 ec27162_8072_1_361

omit g in
@[reducible] noncomputable def ec27162_8072_1_1140 :
    Nat :=
  Nat.mul (nat_lit 256) ec27162_8072_1_1075

omit g in
@[reducible] noncomputable def ec27162_8072_1_1317 :
    Nat :=
  Nat.add ec27162_8072_1_879 ec27162_8072_1_956

omit g in
@[reducible] noncomputable def ec27162_8072_1_1375 :
    Nat :=
  Nat.add ec27162_8072_1_850 ec27162_8072_1_1073

omit g in
@[reducible] noncomputable def ec27162_8072_1_1406 :
    Nat :=
  ec27162_8072_1_92 ec27162_8072_1_1317

omit g in
@[reducible] noncomputable def ec27162_8072_1_1413 :
    Nat :=
  Nat.add ec27162_8072_1_862 ec27162_8072_1_1140

omit g in
@[reducible] noncomputable def ec27162_8072_1_1449 :
    Nat :=
  ec27162_8072_1_88 ec27162_8072_1_1375

omit g in
@[reducible] noncomputable def ec27162_8072_1_1497 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 159)) ec27162_8072_1_1413

omit g in
@[reducible] noncomputable def ec27162_8072_1_1579 :
    Nat :=
  Nat.add ec27162_8072_1_991 ec27162_8072_1_1220

omit g in
@[reducible] noncomputable def ec27162_8072_1_1637 :
    Nat :=
  ec27162_8072_1_88 ec27162_8072_1_1579

omit g in
@[reducible] noncomputable def ec27162_8072_1_1664 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_8072_1_1647

omit g in
@[reducible] noncomputable def ec27162_8072_1_1692 :
    Nat :=
  Nat.add ec27162_8072_1_1422 ec27162_8072_1_875

omit g in
@[reducible] noncomputable def ec27162_8072_1_1768 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 40959)) ec27162_8072_1_1692

omit g in
theorem ec27162_8072_1_2129 :
    ∀ (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec27162_8072_1_1874 ec27162_8072_1_276 ec27162_8072_1_704 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec27162_8072_1_1874 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec27162_8072_1_276) (Nat.mul n ec27162_8072_1_704) :=
  ec27162_8072_1_1891 ec27162_8072_1_276 ec27162_8072_1_704

omit g in
@[reducible] noncomputable def ec27162_8072_1_2288 :
    Nat :=
  Nat.add ec27162_8072_1_1497 ec27162_8072_1_1768

omit g in
theorem ec27162_8072_1_2425 :
    ∀ (H B : Real) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2420 H B) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2420 H B) (Nat.mul (Nat.succ n) k) s :=
  fun (H B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec27162_8072_1_2420 H B)

omit g in
theorem ec27162_8072_1_2426 :
    ∀ (H B x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2420 H B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2420 H B) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2420 H B) (Nat.add k l) Bool.true :=
  fun (H B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec27162_8072_1_2420 H B)

omit g in
theorem ec27162_8072_1_2427 :
    ∀ (H B x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2420 H B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2420 H B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (H B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec27162_8072_1_2420 H B)

omit g in
theorem ec27162_8072_1_2429 :
    ∀ (H B : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2420 H B) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2420 H B) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2420 H B) (Nat.add k l) (Bool.or s t) :=
  fun (H B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec27162_8072_1_2420 H B)

omit g in
theorem ec27162_8072_1_2430 :
    ∀ (H B x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2420 H B) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2420 H B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (H B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec27162_8072_1_2420 H B)

omit g in
theorem ec27162_8072_1_2447 :
    ∀ (H B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7236224) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7236224) ec27162_8072_1_447 (ec27162_8072_1_2384 H B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7236224) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7236224) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7236224) ec27162_8072_1_447 (ec27162_8072_1_2384 H B)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_8072_1_447 d) :=
  fun (H B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 7236224) ec27162_8072_1_447 (ec27162_8072_1_2384 H B)

omit g in
theorem ec27162_8072_1_2452 :
    ∀ (H B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7236224) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7236224) ec27162_8072_1_447 (ec27162_8072_1_2384 H B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7236224) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7236224) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7236224) ec27162_8072_1_447 (ec27162_8072_1_2384 H B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_8072_1_447 d) :=
  fun (H B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 7236224) ec27162_8072_1_447 (ec27162_8072_1_2384 H B)

omit g in
theorem ec27162_8072_1_2455 :
    ∀ (H B x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2451 H B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2451 H B) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2451 H B) (Nat.add k l) Bool.true :=
  fun (H B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec27162_8072_1_2451 H B)

omit g in
theorem ec27162_8072_1_2457 :
    ∀ (H B : Real) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2451 H B) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2451 H B) (Nat.mul (Nat.succ n) k) s :=
  fun (H B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec27162_8072_1_2451 H B)

omit g in
theorem ec27162_8072_1_2458 :
    ∀ (H B x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2451 H B) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2451 H B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (H B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec27162_8072_1_2451 H B)

omit g in
theorem ec27162_8072_1_2459 :
    ∀ (H B x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2451 H B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2451 H B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (H B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec27162_8072_1_2451 H B)

omit g in
theorem ec27162_8072_1_2460 :
    ∀ (H B : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2451 H B) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2451 H B) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2451 H B) (Nat.add k l) (Bool.or s t) :=
  fun (H B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec27162_8072_1_2451 H B)

omit g in
theorem ec27162_8072_1_2470 :
    ∀ (H B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec27162_8072_1_350 (ec27162_8072_1_2428 H B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec27162_8072_1_350 (ec27162_8072_1_2428 H B)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_8072_1_350 d) :=
  fun (H B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 16) ec27162_8072_1_350 (ec27162_8072_1_2428 H B)

omit g in
theorem ec27162_8072_1_2479 :
    ∀ (H B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 43235552526344) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 43235552526344) ec27162_8072_1_335 (ec27162_8072_1_2431 H B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 43235552526344) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 43235552526344) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 43235552526344) ec27162_8072_1_335 (ec27162_8072_1_2431 H B)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_8072_1_335 d) :=
  fun (H B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 43235552526344) ec27162_8072_1_335 (ec27162_8072_1_2431 H B)

omit g in
theorem ec27162_8072_1_2517 :
    ∀ (H B : Real) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2451 H B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec27162_8072_1_276) ec27162_8072_1_609 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2451 H B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec27162_8072_1_276)) (Nat.mul n ec27162_8072_1_609) :=
  fun (H B : Real) ↦ ec27162_8072_1_2459 H B ec27162_8072_1_276 ec27162_8072_1_609

omit g in
theorem ec27162_8072_1_2532 :
    ∀ (H B x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2528 H B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2528 H B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (H B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec27162_8072_1_2528 H B)

omit g in
theorem ec27162_8072_1_2679 :
    ∀ (H B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1604584448) ec27162_8072_1_301 (ec27162_8072_1_1643 H B)) ec27162_8072_1_276 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_8072_1_301 ec27162_8072_1_30) :=
  fun (H B : Real) ↦ ec27162_8072_1_1797 H B ec27162_8072_1_30 ec27162_8072_1_276 (ec27162_8072_1_935 H B) (ec27162_8072_1_2554 H B)

omit g in
theorem ec27162_8072_1_2726 :
    ∀ (H B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 11413922895607785104400) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 11413922895607785104400) ec27162_8072_1_963 (ec27162_8072_1_2707 H B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11413922895607785104400) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 11413922895607785104400) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 11413922895607785104400) ec27162_8072_1_963 (ec27162_8072_1_2707 H B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_8072_1_963 d) :=
  fun (H B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 11413922895607785104400) ec27162_8072_1_963 (ec27162_8072_1_2707 H B)

omit g in
theorem ec27162_8072_1_2728 :
    ∀ (H B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 11413922895607785104400) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 11413922895607785104400) ec27162_8072_1_963 (ec27162_8072_1_2707 H B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11413922895607785104400) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 11413922895607785104400) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 11413922895607785104400) ec27162_8072_1_963 (ec27162_8072_1_2707 H B)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_8072_1_963 d) :=
  fun (H B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 11413922895607785104400) ec27162_8072_1_963 (ec27162_8072_1_2707 H B)

omit g in
theorem ec27162_8072_1_2730 :
    ∀ (H B : Real) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2729 H B) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2729 H B) (Nat.mul (Nat.succ n) k) s :=
  fun (H B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec27162_8072_1_2729 H B)

omit g in
theorem ec27162_8072_1_2731 :
    ∀ (H B x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2729 H B) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2729 H B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (H B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec27162_8072_1_2729 H B)

omit g in
theorem ec27162_8072_1_2732 :
    ∀ (H B x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2729 H B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2729 H B) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2729 H B) (Nat.add k l) Bool.true :=
  fun (H B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec27162_8072_1_2729 H B)

omit g in
theorem ec27162_8072_1_2733 :
    ∀ (H B : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2729 H B) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2729 H B) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2729 H B) (Nat.add k l) (Bool.or s t) :=
  fun (H B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec27162_8072_1_2729 H B)

omit g in
theorem ec27162_8072_1_2734 :
    ∀ (H B x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2729 H B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2729 H B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (H B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec27162_8072_1_2729 H B)

omit g in
theorem ec27162_8072_1_2735 :
    ∀ (H B x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2729 H B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2729 H B) y l → @Eq.{1} Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2729 H B) (Nat.add k l) Bool.false :=
  fun (H B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec27162_8072_1_2729 H B)

omit g in
theorem ec27162_8072_1_2784 :
    ∀ (H B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec27162_8072_1_350 (ec27162_8072_1_2428 H B)) (ec27162_8072_1_1535 H B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_8072_1_350 ec27162_8072_1_207) :=
  fun (H B : Real) ↦ ec27162_8072_1_2470 H B ec27162_8072_1_207 (ec27162_8072_1_1535 H B) (ec27162_8072_1_2075 H B) (ec27162_8072_1_2476 H B)

omit g in
theorem ec27162_8072_1_2796 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 88616) ec27162_8072_1_450 ec27162_8072_1_1658) ec27162_8072_1_276 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_8072_1_450 (nat_lit 1)) :=
  ec27162_8072_1_1866 (nat_lit 1) ec27162_8072_1_276 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 88616)) ec27162_8072_1_2760

omit g in
theorem ec27162_8072_1_2797 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17874000) ec27162_8072_1_490 ec27162_8072_1_1666) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec27162_8072_1_276) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_8072_1_490 (nat_lit 1)) :=
  ec27162_8072_1_1873 (nat_lit 1) ec27162_8072_1_276 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 17874000)) ec27162_8072_1_2758

omit g in
theorem ec27162_8072_1_2803 :
    ∀ (H B K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2186836) ec27162_8072_1_1320 (ec27162_8072_1_2788 H B K) ec27162_8072_1_1320 (ec27162_8072_1_2788 H B K) :=
  fun (H B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 2186836) ec27162_8072_1_1320 (ec27162_8072_1_2788 H B K)

omit g in
theorem ec27162_8072_1_2805 :
    ∀ (H B K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2186836) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2186836) ec27162_8072_1_1320 (ec27162_8072_1_2788 H B K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2186836) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2186836) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2186836) ec27162_8072_1_1320 (ec27162_8072_1_2788 H B K)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_8072_1_1320 d) :=
  fun (H B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 2186836) ec27162_8072_1_1320 (ec27162_8072_1_2788 H B K)

omit g in
theorem ec27162_8072_1_2806 :
    ∀ (H B K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2186836) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2186836) ec27162_8072_1_1320 (ec27162_8072_1_2788 H B K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2186836) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2186836) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2186836) ec27162_8072_1_1320 (ec27162_8072_1_2788 H B K)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_8072_1_1320 d) :=
  fun (H B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 2186836) ec27162_8072_1_1320 (ec27162_8072_1_2788 H B K)

omit g in
theorem ec27162_8072_1_2807 :
    ∀ (H B K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2186836) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2186836) ec27162_8072_1_1320 (ec27162_8072_1_2788 H B K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2186836) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2186836) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2186836) ec27162_8072_1_1320 (ec27162_8072_1_2788 H B K) d t :=
  fun (H B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 2186836) ec27162_8072_1_1320 (ec27162_8072_1_2788 H B K)

omit g in
theorem ec27162_8072_1_2808 :
    ∀ (H B K x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2804 H B K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2804 H B K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (H B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec27162_8072_1_2804 H B K)

omit g in
theorem ec27162_8072_1_2810 :
    ∀ (H B K x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2804 H B K) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2804 H B K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (H B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec27162_8072_1_2804 H B K)

omit g in
theorem ec27162_8072_1_2811 :
    ∀ (H B K x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2804 H B K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2804 H B K) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2804 H B K) (Nat.add k l) Bool.true :=
  fun (H B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec27162_8072_1_2804 H B K)

omit g in
theorem ec27162_8072_1_2812 :
    ∀ (H B K x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2804 H B K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2804 H B K) y l → @Eq.{1} Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2804 H B K) (Nat.add k l) Bool.false :=
  fun (H B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec27162_8072_1_2804 H B K)

omit g in
theorem ec27162_8072_1_2813 :
    ∀ (H B K x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2804 H B K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2804 H B K) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2804 H B K) (Nat.add k l) Bool.false :=
  fun (H B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec27162_8072_1_2804 H B K)

omit g in
theorem ec27162_8072_1_2814 :
    ∀ (H B K x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2804 H B K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2804 H B K) y l → @Eq.{1} Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2804 H B K) (Nat.add k l) Bool.false :=
  fun (H B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec27162_8072_1_2804 H B K)

omit g in
theorem ec27162_8072_1_2815 :
    ∀ (H B K : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2804 H B K) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2804 H B K) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2804 H B K) (Nat.add k l) (Bool.or s t) :=
  fun (H B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec27162_8072_1_2804 H B K)

omit g in
theorem ec27162_8072_1_2816 :
    ∀ (H B K x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2804 H B K) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2804 H B K) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2804 H B K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (H B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec27162_8072_1_2804 H B K)

omit g in
theorem ec27162_8072_1_2817 :
    ∀ (H B K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2804 H B K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (H B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec27162_8072_1_2804 H B K)

omit g in
theorem ec27162_8072_1_2818 :
    ∀ (H B K x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2804 H B K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2804 H B K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2804 H B K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k l) :=
  fun (H B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec27162_8072_1_2804 H B K)

omit g in
theorem ec27162_8072_1_2874 :
    ∀ (H B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 14148703232) ec27162_8072_1_367 (ec27162_8072_1_2337 H B)) ec27162_8072_1_276 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_8072_1_367 (nat_lit 1)) :=
  fun (H B : Real) ↦ ec27162_8072_1_2398 H B (nat_lit 1) ec27162_8072_1_276 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 14148703232)) (ec27162_8072_1_2838 H B)

omit g in
theorem ec27162_8072_1_2875 :
    ∀ (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 33960960) ec27162_8072_1_526 (ec27162_8072_1_2111 B)) ec27162_8072_1_276 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_8072_1_526 (nat_lit 1)) :=
  fun (B : Real) ↦ ec27162_8072_1_2223 B (nat_lit 1) ec27162_8072_1_276 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 33960960)) (ec27162_8072_1_2861 B)

omit g in
theorem ec27162_8072_1_2888 :
    ∀ (H B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 43235552526344) ec27162_8072_1_335 (ec27162_8072_1_2431 H B)) ec27162_8072_1_276 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_8072_1_335 (nat_lit 1)) :=
  fun (H B : Real) ↦ ec27162_8072_1_2479 H B (nat_lit 1) ec27162_8072_1_276 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 43235552526344)) (ec27162_8072_1_2867 H B)

omit g in
theorem ec27162_8072_1_2901 :
    ∀ (H B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5179720) ec27162_8072_1_476 (ec27162_8072_1_2341 H B)) ec27162_8072_1_276 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_8072_1_476 (nat_lit 1)) :=
  fun (H B : Real) ↦ ec27162_8072_1_2416 H B (nat_lit 1) ec27162_8072_1_276 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5179720)) (ec27162_8072_1_2884 H B)

omit g in
theorem ec27162_8072_1_2906 :
    ∀ (H B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7236224) ec27162_8072_1_447 (ec27162_8072_1_2384 H B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec27162_8072_1_276) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_8072_1_447 (nat_lit 1)) :=
  fun (H B : Real) ↦ ec27162_8072_1_2452 H B (nat_lit 1) ec27162_8072_1_276 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 7236224)) (ec27162_8072_1_2892 H B)

omit g in
theorem ec27162_8072_1_2921 :
    ∀ (H B K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2186836) ec27162_8072_1_1320 (ec27162_8072_1_2788 H B K) ec27162_8072_1_1284 (ec27162_8072_1_2766 H B K) :=
  fun (H B K : Real) ↦ ec27162_8072_1_2807 H B K ec27162_8072_1_1284 ec27162_8072_1_147 (ec27162_8072_1_2766 H B K) (ec27162_8072_1_2803 H B K)

omit g in
theorem ec27162_8072_1_2952 :
    ∀ (H B K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2186836) ec27162_8072_1_1320 (ec27162_8072_1_2788 H B K) ec27162_8072_1_1268 (ec27162_8072_1_2752 H B K) :=
  fun (H B K : Real) ↦ ec27162_8072_1_2807 H B K ec27162_8072_1_1268 ec27162_8072_1_141 (ec27162_8072_1_2752 H B K) (ec27162_8072_1_2921 H B K)

omit g in
theorem ec27162_8072_1_2955 :
    ∀ (H B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 11413922895607785104400) ec27162_8072_1_963 (ec27162_8072_1_2707 H B) ec27162_8072_1_347 (ec27162_8072_1_2345 H B) :=
  fun (H B : Real) ↦ ec27162_8072_1_2727 H B ec27162_8072_1_347 ec27162_8072_1_1179 (ec27162_8072_1_2345 H B) (ec27162_8072_1_2943 H B)

omit g in
theorem ec27162_8072_1_2958 :
    ∀ (H B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 11413922895607785104400) ec27162_8072_1_963 (ec27162_8072_1_2707 H B)) (ec27162_8072_1_1526 H B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_8072_1_963 ec27162_8072_1_169) :=
  fun (H B : Real) ↦ ec27162_8072_1_2728 H B ec27162_8072_1_169 (ec27162_8072_1_1526 H B) (ec27162_8072_1_1892 H B) (ec27162_8072_1_2955 H B)

omit g in
theorem ec27162_8072_1_2959 :
    ∀ (H B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 11413922895607785104400) ec27162_8072_1_963 (ec27162_8072_1_2707 H B) ec27162_8072_1_169 (ec27162_8072_1_1892 H B) :=
  fun (H B : Real) ↦ ec27162_8072_1_2727 H B ec27162_8072_1_169 (ec27162_8072_1_1526 H B) (ec27162_8072_1_1892 H B) (ec27162_8072_1_2955 H B)

omit g in
theorem ec27162_8072_1_2961 :
    ∀ (H B K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2186836) ec27162_8072_1_1320 (ec27162_8072_1_2788 H B K) ec27162_8072_1_1210 (ec27162_8072_1_2736 H B K) :=
  fun (H B K : Real) ↦ ec27162_8072_1_2807 H B K ec27162_8072_1_1210 ec27162_8072_1_148 (ec27162_8072_1_2736 H B K) (ec27162_8072_1_2952 H B K)

omit g in
theorem ec27162_8072_1_2962 :
    ∀ (H B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 11413922895607785104400) ec27162_8072_1_963 (ec27162_8072_1_2707 H B) ec27162_8072_1_70 ec27162_8072_1_719 :=
  fun (H B : Real) ↦ ec27162_8072_1_2727 H B ec27162_8072_1_70 (ec27162_8072_1_1587 H B) ec27162_8072_1_719 (ec27162_8072_1_2959 H B)

omit g in
theorem ec27162_8072_1_2966 :
    ∀ (H B K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2186836) ec27162_8072_1_1320 (ec27162_8072_1_2788 H B K) ec27162_8072_1_1176 (ec27162_8072_1_2697 H B K) :=
  fun (H B K : Real) ↦ ec27162_8072_1_2807 H B K ec27162_8072_1_1176 ec27162_8072_1_137 (ec27162_8072_1_2697 H B K) (ec27162_8072_1_2961 H B K)

omit g in
theorem ec27162_8072_1_2970 :
    ∀ (H B K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2186836) ec27162_8072_1_1320 (ec27162_8072_1_2788 H B K) ec27162_8072_1_1121 (ec27162_8072_1_2629 H B K) :=
  fun (H B K : Real) ↦ ec27162_8072_1_2807 H B K ec27162_8072_1_1121 ec27162_8072_1_1536 (ec27162_8072_1_2629 H B K) (ec27162_8072_1_2966 H B K)

omit g in
theorem ec27162_8072_1_2972 :
    ∀ (H B K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2186836) ec27162_8072_1_1320 (ec27162_8072_1_2788 H B K) ec27162_8072_1_1066 (ec27162_8072_1_2578 H B K) :=
  fun (H B K : Real) ↦ ec27162_8072_1_2807 H B K ec27162_8072_1_1066 (ec27162_8072_1_111 K) (ec27162_8072_1_2578 H B K) (ec27162_8072_1_2970 H B K)

omit g in
theorem ec27162_8072_1_2976 :
    ∀ (H B K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2186836) ec27162_8072_1_1320 (ec27162_8072_1_2788 H B K) ec27162_8072_1_955 (ec27162_8072_1_2515 H B K) :=
  fun (H B K : Real) ↦ ec27162_8072_1_2807 H B K ec27162_8072_1_955 (ec27162_8072_1_109 B) (ec27162_8072_1_2515 H B K) (ec27162_8072_1_2972 H B K)

omit g in
theorem ec27162_8072_1_2977 :
    ∀ (H B K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2186836) ec27162_8072_1_1320 (ec27162_8072_1_2788 H B K) ec27162_8072_1_806 (ec27162_8072_1_2393 H K) :=
  fun (H B K : Real) ↦ ec27162_8072_1_2807 H B K ec27162_8072_1_806 (ec27162_8072_1_706 H B) (ec27162_8072_1_2393 H K) (ec27162_8072_1_2976 H B K)

omit g in
theorem ec27162_8072_1_2980 :
    ∀ (H B K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2186836) ec27162_8072_1_1320 (ec27162_8072_1_2788 H B K) ec27162_8072_1_698 (ec27162_8072_1_2300 H K) :=
  fun (H B K : Real) ↦ ec27162_8072_1_2807 H B K ec27162_8072_1_698 (ec27162_8072_1_266 K) (ec27162_8072_1_2300 H K) (ec27162_8072_1_2977 H B K)

omit g in
theorem ec27162_8072_1_2981 :
    ∀ (H B K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2186836) ec27162_8072_1_1320 (ec27162_8072_1_2788 H B K) ec27162_8072_1_522 (ec27162_8072_1_2169 H K) :=
  fun (H B K : Real) ↦ ec27162_8072_1_2807 H B K ec27162_8072_1_522 (ec27162_8072_1_108 H) (ec27162_8072_1_2169 H K) (ec27162_8072_1_2980 H B K)

omit g in
theorem ec27162_8072_1_2983 :
    ∀ (H B K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2186836) ec27162_8072_1_1320 (ec27162_8072_1_2788 H B K) ec27162_8072_1_308 ec27162_8072_1_1808 :=
  fun (H B K : Real) ↦ ec27162_8072_1_2807 H B K ec27162_8072_1_308 (ec27162_8072_1_928 H K) ec27162_8072_1_1808 (ec27162_8072_1_2981 H B K)

omit g in
theorem ec27162_8072_1_2985 :
    ∀ (H B K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2186836) ec27162_8072_1_1320 (ec27162_8072_1_2788 H B K) ec27162_8072_1_191 ec27162_8072_1_1231 :=
  fun (H B K : Real) ↦ ec27162_8072_1_2807 H B K ec27162_8072_1_191 ec27162_8072_1_1179 ec27162_8072_1_1231 (ec27162_8072_1_2983 H B K)

omit g in
theorem ec27162_8072_1_2986 :
    ∀ (H B K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2186836) ec27162_8072_1_1320 (ec27162_8072_1_2788 H B K)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec27162_8072_1_1179) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_8072_1_1320 ec27162_8072_1_191) :=
  fun (H B K : Real) ↦ ec27162_8072_1_2805 H B K ec27162_8072_1_191 ec27162_8072_1_1179 ec27162_8072_1_1231 (ec27162_8072_1_2983 H B K)

omit g in
theorem ec27162_8072_1_2987 :
    ∀ (H B K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2186836) ec27162_8072_1_1320 (ec27162_8072_1_2788 H B K)) ec27162_8072_1_1179 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_8072_1_1320 ec27162_8072_1_191) :=
  fun (H B K : Real) ↦ ec27162_8072_1_2806 H B K ec27162_8072_1_191 ec27162_8072_1_1179 ec27162_8072_1_1231 (ec27162_8072_1_2983 H B K)

omit g in
theorem ec27162_8072_1_2989 :
    ∀ (H B K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2186836) ec27162_8072_1_1320 (ec27162_8072_1_2788 H B K) ec27162_8072_1_10 ec27162_8072_1_670 :=
  fun (H B K : Real) ↦ ec27162_8072_1_2807 H B K ec27162_8072_1_10 ec27162_8072_1_416 ec27162_8072_1_670 (ec27162_8072_1_2985 H B K)

omit g in
theorem ec27162_8072_1_3034 :
    ∀ (H B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2729 H B) (Nat.add ec27162_8072_1_1662 ec27162_8072_1_1836) (Bool.or Bool.false Bool.false) :=
  fun (H B : Real) ↦ ec27162_8072_1_2733 H B ec27162_8072_1_1662 ec27162_8072_1_1836 Bool.false Bool.false (ec27162_8072_1_2730 H B ec27162_8072_1_1619 Bool.false (nat_lit 99) (ec27162_8072_1_2735 H B (ec27162_8072_1_1587 H B) (ec27162_8072_1_1526 H B) ec27162_8072_1_1123 ec27162_8072_1_1170 (ec27162_8072_1_2726 H B ec27162_8072_1_70 (ec27162_8072_1_1587 H B) ec27162_8072_1_719 (ec27162_8072_1_2959 H B)) (ec27162_8072_1_2958 H B) (ec27162_8072_1_1554 H B))) (ec27162_8072_1_2730 H B ec27162_8072_1_1790 Bool.false (nat_lit 99) (ec27162_8072_1_2735 H B (ec27162_8072_1_1562 H B) (ec27162_8072_1_551 H B) ec27162_8072_1_1221 ec27162_8072_1_1294 (ec27162_8072_1_2734 H B (ec27162_8072_1_1526 H B) ec27162_8072_1_1178 (nat_lit 100) (ec27162_8072_1_2726 H B ec27162_8072_1_169 (ec27162_8072_1_1526 H B) (ec27162_8072_1_1892 H B) (ec27162_8072_1_2955 H B))) (ec27162_8072_1_2728 H B ec27162_8072_1_703 (ec27162_8072_1_551 H B) (ec27162_8072_1_2576 H B) (ec27162_8072_1_2903 H B)) (ec27162_8072_1_2938 H B)))

omit g in
theorem ec27162_8072_1_3047 :
    ∀ (H B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2729 H B) ec27162_8072_1_2375 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2729 H B) (Nat.add ec27162_8072_1_2336 ec27162_8072_1_2375) (Bool.or Bool.false Bool.true) :=
  fun (H B : Real) ↦ ec27162_8072_1_2733 H B ec27162_8072_1_2336 ec27162_8072_1_2375 Bool.false Bool.true (ec27162_8072_1_3034 H B)

omit g in
theorem ec27162_8072_1_3397 :
    ∀ (H B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec27162_8072_1_350 (ec27162_8072_1_2428 H B)) (ec27162_8072_1_1535 H B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_8072_1_350 ec27162_8072_1_207) :=
  fun (H B : Real) ↦ ec27162_8072_1_2784 H B

omit g in
theorem ec27162_8072_1_3399 :
    ∀ (H B x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2729 H B) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2729 H B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (H B : Real) ↦ ec27162_8072_1_2731 H B

omit g in
theorem ec27162_8072_1_3404 :
    ∀ (H B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 43235552526344) ec27162_8072_1_335 (ec27162_8072_1_2431 H B) ec27162_8072_1_175 (ec27162_8072_1_2077 H B) :=
  fun (H B : Real) ↦ ec27162_8072_1_2783 H B

omit g in
theorem ec27162_8072_1_3405 :
    ∀ (H B x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2528 H B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2528 H B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (H B : Real) ↦ ec27162_8072_1_2532 H B

omit g in
theorem ec27162_8072_1_3407 :
    ∀ (H B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 11413922895607785104400) ec27162_8072_1_963 (ec27162_8072_1_2707 H B) ec27162_8072_1_963 (ec27162_8072_1_2707 H B) :=
  fun (H B : Real) ↦ ec27162_8072_1_2725 H B

/-! ## Lift -/

end OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_TransportParameters
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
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

@[reducible] noncomputable def ec74239_1547_1_300 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec74239_1547_1_295

@[reducible] noncomputable def ec74239_1547_1_310 :
    Nat :=
  ec74239_1547_1_300 (nat_lit 1)

@[reducible] noncomputable def ec74239_1547_1_322 :
    Nat :=
  ec74239_1547_1_300 ec74239_1547_1_14

@[reducible] noncomputable def ec74239_1547_1_333 :
    Nat :=
  Nat.mul (nat_lit 14) ec74239_1547_1_322

@[reducible] noncomputable def ec74239_1547_1_429 :
    Nat :=
  ec74239_1547_1_300 ec74239_1547_1_264

@[reducible] noncomputable def ec74239_1547_1_528 :
    Nat :=
  Nat.add ec74239_1547_1_429 ec74239_1547_1_333

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end
end


