-- Prove2me | Definitions.hex_59.hex_eb.Def_OAIQ844VE449
-- name    : OAIQ844VE449
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-17T00:04:53.540935+00:00
-- url     : https://prove2.me/theorems/59eb6ebe-ba8a-523a-b5ab-8b8621b39093
-- title:
--   Definitions bundle OAIQ844VE449 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 12 declarations of OpenAI's Lean: 3 definitions and 9 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_2864_1_233`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_2864_1_508`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_2864_1_522`.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Obstruction_PaddedPath`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/PaddedPath.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE440`, `OAIQ844VE441`, `OAIQ844VE442` and `OAIQ844VE444` of this split.
--
--   **Imported by** (directly, in this split): the bundle `OAIQ844VE472`.
-- source:
--   OpenAI, Vojta's conjecture and strong Bombieri-Lang, OpenAI Math Release, December 11, 2026, https://github.com/openai/math (result family 383; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/NumberTheory at commit 0a7d702

import Lean
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Algebra.Group.Pointwise.Set.ListOfFn
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Taylor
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
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.List.Nodup
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Real.Basic
import Mathlib.Data.ZMod.Basic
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
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.GCongr
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_70.hex_ce.Def_OAIQ844VE440
import Definitions.hex_d5.hex_fd.Def_OAIQ844VE441
import Definitions.hex_33.hex_a9.Def_OAIQ844VE442
import Definitions.hex_8b.hex_b5.Def_OAIQ844VE444

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_PaddedPath
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatN_1 _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# From encoded lists to padded lists

At the initial scale match each block of the padding list to its right
translate by the corresponding small mask. Correct the translated list
modulo `ℓ^s` to obtain its encoding. At the final scale, centrality of the
translation allows us to use the same matching permutation at every label.
-/

section
noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport

open ABC.Effective.Fold (Tiny reduceHom_central)
open OAI.NumberTheory.ABC Decoder Transport Real

variable {P : ProbeParameters} {C : Setup P} {L : ℝ}
    (b : Pad C L)

attribute [local instance] s_ne_zero

theorem Pad.start {x : Mask P} (hx : _root_.OAI.NumberTheory.ABC.Effective.Fold.Tiny (span P 380) x) :
    CongruentTransport C (fun _ => b.mask) (fun i => b.enc i x)
      (connFee P) := by
  have hx' : FitsLabel (P := P) (fun _ => x) := fun _ _ => ⟨hx, rfl⟩
  exact (CongruentTransport.of_match C (b.match_small hx) (fun _ => id)).trans
    (b.to_enc (x := fun _ => x) hx')

variable (y : Label P → ℤ)

variable (hy : Admissible P y)
include hy

omit hy in
@[reducible] noncomputable def ec27420_2864_1_233 :
    Nat :=
  ec27420_2864_1_153 ec27420_2864_1_53

omit hy in
@[reducible] noncomputable def ec27420_2864_1_508 :
    Nat :=
  Nat.add ec27420_2864_1_368 ec27420_2864_1_233

omit hy in
@[reducible] noncomputable def ec27420_2864_1_522 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 639999)) ec27420_2864_1_508

omit hy in
theorem ec27420_2864_1_542 :
    ∀ (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec27420_2864_1_534 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec27420_2864_1_534 y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec27420_2864_1_534 (Nat.add k l) Bool.true :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec27420_2864_1_534

omit hy in
theorem ec27420_2864_1_543 :
    ∀ (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec27420_2864_1_534 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec27420_2864_1_534 l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec27420_2864_1_534 (Nat.add k l) (Bool.or s t) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec27420_2864_1_534

omit hy in
theorem ec27420_2864_1_544 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec27420_2864_1_534 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec27420_2864_1_534 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec27420_2864_1_534

omit hy in
theorem ec27420_2864_1_701 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec27420_2864_1_74 ec27420_2864_1_513 ec27420_2864_1_40 ec27420_2864_1_429 :=
  ec27420_2864_1_545 ec27420_2864_1_40 ec27420_2864_1_31 ec27420_2864_1_429 ec27420_2864_1_549

omit hy in
theorem ec27420_2864_1_702 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec27420_2864_1_82 ec27420_2864_1_512 ec27420_2864_1_47 ec27420_2864_1_270 :=
  ec27420_2864_1_546 ec27420_2864_1_47 ec27420_2864_1_277 ec27420_2864_1_270 ec27420_2864_1_556

omit hy in
theorem ec27420_2864_1_726 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec27420_2864_1_82 ec27420_2864_1_512 ec27420_2864_1_18 ec27420_2864_1_185 :=
  ec27420_2864_1_546 ec27420_2864_1_18 ec27420_2864_1_38 ec27420_2864_1_185 ec27420_2864_1_702

omit hy in
theorem ec27420_2864_1_732 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec27420_2864_1_74 ec27420_2864_1_513 ec27420_2864_1_8 ec27420_2864_1_167 :=
  ec27420_2864_1_545 ec27420_2864_1_8 ec27420_2864_1_277 ec27420_2864_1_167 ec27420_2864_1_701

omit hy in
theorem ec27420_2864_1_744 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 55670000) ec27420_2864_1_132 ec27420_2864_1_488 ec27420_2864_1_21 ec27420_2864_1_131 :=
  ec27420_2864_1_535 ec27420_2864_1_21 ec27420_2864_1_62 ec27420_2864_1_131 ec27420_2864_1_727

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end
end


