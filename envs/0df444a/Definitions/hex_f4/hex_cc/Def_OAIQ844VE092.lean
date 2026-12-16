-- Prove2me | Definitions.hex_f4.hex_cc.Def_OAIQ844VE092
-- name    : OAIQ844VE092
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T17:24:38.535804+00:00
-- url     : https://prove2.me/theorems/f4cc4350-c97f-53cb-b3e2-0b92da65d7c4
-- title:
--   Definitions bundle OAIQ844VE092 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 282 declarations of OpenAI's Lean: 269 definitions and 13 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup.ec27162_4222_1_1000`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup.ec27162_4222_1_1004`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup.ec27162_4222_1_1009`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup.ec27162_4222_1_101`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup.ec27162_4222_1_1011`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup.ec27162_4222_1_1014`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup.ec27162_4222_1_1016`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup.ec27162_4222_1_1049`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup.ec27162_4222_1_1050`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup.ec27162_4222_1_1054`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup.ec27162_4222_1_1056`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup.ec27162_4222_1_1068`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup.ec27162_4222_1_1073`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup.ec27162_4222_1_1079`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup.ec27162_4222_1_108`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup.ec27162_4222_1_1080`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup.ec27162_4222_1_1082`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup.ec27162_4222_1_1085`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup.ec27162_4222_1_1086`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup.ec27162_4222_1_1091`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup.ec27162_4222_1_1094`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup.ec27162_4222_1_1095`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup.ec27162_4222_1_1097`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup.ec27162_4222_1_1098`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup.ec27162_4222_1_1104`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup.ec27162_4222_1_1105`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup.ec27162_4222_1_1111`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup.ec27162_4222_1_1115`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup.ec27162_4222_1_1118`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup.ec27162_4222_1_1121`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup.ec27162_4222_1_1124`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup.ec27162_4222_1_1125`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup.ec27162_4222_1_1128`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup.ec27162_4222_1_1130`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup.ec27162_4222_1_1131`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup.ec27162_4222_1_1133`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup.ec27162_4222_1_1134`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup.ec27162_4222_1_1140`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup.ec27162_4222_1_1142`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup.ec27162_4222_1_1146` and 229 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Jacobian_BasePowers`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/BasePowers.lean), [`EffectiveVojta_Jacobian_ShortRows`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/ShortRows.lean), [`EffectiveVojta_Jacobian_SingleTargetGluing`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/SingleTargetGluing.lean), [`EffectiveVojta_Jacobian_TargetDigits`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/TargetDigits.lean), [`EffectiveVojta_Jacobian_TargetSplitting`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/TargetSplitting.lean), [`EffectiveVojta_Obstruction_SimulationPrimes`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/SimulationPrimes.lean), [`EffectiveVojta_Obstruction_TransportParameters`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/TransportParameters.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE056`, `OAIQ844VE058`, `OAIQ844VE061`, `OAIQ844VE062`, `OAIQ844VE064`, `OAIQ844VE066`, `OAIQ844VE067`, `OAIQ844VE068` and `OAIQ844VE071` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE114`, `OAIQ844VE118`, `OAIQ844VE119` and `OAIQ844VE120`.
-- source:
--   OpenAI, Vojta's conjecture and strong Bombieri-Lang, OpenAI Math Release, December 11, 2026, https://github.com/openai/math (result family 383; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/NumberTheory at commit 0a7d702

import Lean
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.CharP.Defs
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.ForwardDiff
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
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.Ring.TransferInstance
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
import Mathlib.Analysis.RCLike.Extend
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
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
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Card
import Mathlib.Data.Sym.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Perfect
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Gershgorin
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Matrix.Trace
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
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.Order.Filter.AtTopBot.Basic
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
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.MvPolynomial.Expand
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.RingTheory.WittVector.Identities
import Mathlib.RingTheory.WittVector.Teichmuller
import Mathlib.RingTheory.WittVector.Truncated
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_4b.hex_3e.Def_OAIQ844VE056
import Definitions.hex_18.hex_b9.Def_OAIQ844VE058
import Definitions.hex_f6.hex_60.Def_OAIQ844VE061
import Definitions.hex_a7.hex_0e.Def_OAIQ844VE062
import Definitions.hex_04.hex_31.Def_OAIQ844VE064
import Definitions.hex_96.hex_66.Def_OAIQ844VE066
import Definitions.hex_6f.hex_c5.Def_OAIQ844VE067
import Definitions.hex_f3.hex_e4.Def_OAIQ844VE068
import Definitions.hex_92.hex_07.Def_OAIQ844VE071

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_BasePowers
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldQ _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instIntCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Jets of base powers

At integer centers, high Frobenius powers in the base slots have constant jets.
-/

section
namespace OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing
open OAI.NumberTheory.ABC.Witt Filter MvPolynomial

variable (p s : ℕ) {ι : Type}

variable [Fact p.Prime]

variable [NeZero s] (z : ι → ℤ)

lemma jet_basePower (i : ι) :
    Jet (center p s z) (lastWeight p s / 2) (basePower p s i) (z i) := by
  refine Charts.jet_value ?_ (half_lt_self (lastWeight_pos p s))
  rw [waeval_X, ← W.base_apply, center, map_intCast]

lemma eval_basePower (i : ι) : waeval (center p s z) (basePower p s i) = z i := by
  rw [(jet_basePower p s z i).waeval (by positivity), map_intCast]

end OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_ShortRows
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture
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

namespace Setup

include g

omit g in
@[reducible] noncomputable def ec27162_4222_1_98 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_4222_1_72

omit g in
@[reducible] noncomputable def ec27162_4222_1_99 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_4222_1_72

omit g in
@[reducible] noncomputable def ec27162_4222_1_101 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_4222_1_88

omit g in
@[reducible] noncomputable def ec27162_4222_1_108 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_4222_1_88

omit g in
@[reducible] noncomputable def ec27162_4222_1_134 :
    (A D κ H c : Real) → (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) → Fintype.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData.σ A D κ H c S) :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ @OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData.finσ A D κ H c S

omit g in
@[reducible] noncomputable def ec27162_4222_1_139 :
    Nat :=
  ec27162_4222_1_99 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_4222_1_140 :
    (A D κ H c : Real) → (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) → Fintype.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData.τ A D κ H c S) :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ @OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData.finτ A D κ H c S

omit g in
@[reducible] noncomputable def ec27162_4222_1_143 :
    Nat :=
  ec27162_4222_1_101 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_4222_1_153 :
    Nat :=
  ec27162_4222_1_108 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_4222_1_161 :
    Nat :=
  ec27162_4222_1_98 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_4222_1_201 :
    Nat :=
  ec27162_4222_1_101 ec27162_4222_1_48

omit g in
@[reducible] noncomputable def ec27162_4222_1_211 :
    Nat :=
  Nat.mul (nat_lit 70) ec27162_4222_1_153

omit g in
@[reducible] noncomputable def ec27162_4222_1_219 :
    Nat :=
  ec27162_4222_1_108 ec27162_4222_1_48

omit g in
@[reducible] noncomputable def ec27162_4222_1_259 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_4222_1_228

omit g in
@[reducible] noncomputable def ec27162_4222_1_261 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_4222_1_215

omit g in
@[reducible] noncomputable def ec27162_4222_1_262 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_4222_1_228

omit g in
@[reducible] noncomputable def ec27162_4222_1_263 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_4222_1_215

omit g in
@[reducible] noncomputable def ec27162_4222_1_293 :
    Nat :=
  Nat.mul (nat_lit 100) ec27162_4222_1_201

omit g in
@[reducible] noncomputable def ec27162_4222_1_302 :
    Nat :=
  ec27162_4222_1_259 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_4222_1_318 :
    Nat :=
  ec27162_4222_1_263 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_4222_1_325 :
    Nat :=
  ec27162_4222_1_261 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_4222_1_345 :
    Nat :=
  Nat.mul (nat_lit 10000000000) ec27162_4222_1_318

omit g in
@[reducible] noncomputable def ec27162_4222_1_347 :
    Nat :=
  Nat.add (nat_lit 0) ec27162_4222_1_325

omit g in
@[reducible] noncomputable def ec27162_4222_1_353 :
    Nat :=
  Nat.mul (nat_lit 18446744073709551616) ec27162_4222_1_302

omit g in
@[reducible] noncomputable def ec27162_4222_1_357 :
    Nat :=
  ec27162_4222_1_263 ec27162_4222_1_7

omit g in
@[reducible] noncomputable def ec27162_4222_1_360 :
    Nat :=
  ec27162_4222_1_259 ec27162_4222_1_19

omit g in
@[reducible] noncomputable def ec27162_4222_1_377 :
    Nat :=
  ec27162_4222_1_262 ec27162_4222_1_19

omit g in
@[reducible] noncomputable def ec27162_4222_1_382 :
    Nat :=
  ec27162_4222_1_261 ec27162_4222_1_7

omit g in
@[reducible] noncomputable def ec27162_4222_1_384 :
    Nat :=
  Nat.mul (nat_lit 7) ec27162_4222_1_325

omit g in
@[reducible] noncomputable def ec27162_4222_1_398 :
    (A D κ H c : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → Nat :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ @Fintype.card.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData.σ A D κ H c S) (ec27162_4222_1_134 A D κ H c S)

omit g in
@[reducible] noncomputable def ec27162_4222_1_404 :
    (A D κ H c : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → Nat :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ @Fintype.card.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData.τ A D κ H c S) (ec27162_4222_1_140 A D κ H c S)

omit g in
@[reducible] noncomputable def ec27162_4222_1_411 :
    Nat :=
  ec27162_4222_1_262 ec27162_4222_1_87

omit g in
@[reducible] noncomputable def ec27162_4222_1_428 :
    Nat :=
  ec27162_4222_1_262 ec27162_4222_1_138

omit g in
@[reducible] noncomputable def ec27162_4222_1_431 :
    Nat :=
  Nat.mul (nat_lit 3) ec27162_4222_1_411

omit g in
@[reducible] noncomputable def ec27162_4222_1_443 :
    (A D κ H c : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → Real :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_15 (ec27162_4222_1_398 A D κ H c S)

omit g in
@[reducible] noncomputable def ec27162_4222_1_444 :
    (A D κ H c : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → Real :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_15 (ec27162_4222_1_404 A D κ H c S)

omit g in
@[reducible] noncomputable def ec27162_4222_1_466 :
    (A D κ H c : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → Real :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec27162_4222_1_444 A D κ H c S)

omit g in
@[reducible] noncomputable def ec27162_4222_1_486 :
    (A D κ H c : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → Real :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec27162_4222_1_466 A D κ H c S)

omit g in
@[reducible] noncomputable def ec27162_4222_1_487 :
    (A D κ H c : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → Nat → Nat :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_154 (ec27162_4222_1_398 A D κ H c S)

omit g in
@[reducible] noncomputable def ec27162_4222_1_490 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_4222_1_476

omit g in
@[reducible] noncomputable def ec27162_4222_1_491 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_4222_1_476

omit g in
@[reducible] noncomputable def ec27162_4222_1_500 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec27162_4222_1_475

omit g in
@[reducible] noncomputable def ec27162_4222_1_505 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec27162_4222_1_475

omit g in
@[reducible] noncomputable def ec27162_4222_1_526 :
    Nat :=
  ec27162_4222_1_490 ec27162_4222_1_43

omit g in
@[reducible] noncomputable def ec27162_4222_1_539 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_4222_1_521

omit g in
@[reducible] noncomputable def ec27162_4222_1_540 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_4222_1_521

omit g in
@[reducible] noncomputable def ec27162_4222_1_549 :
    Nat :=
  Nat.add ec27162_4222_1_353 ec27162_4222_1_377

omit g in
@[reducible] noncomputable def ec27162_4222_1_553 :
    Nat :=
  Nat.mul (nat_lit 18446744073709551616) ec27162_4222_1_526

omit g in
@[reducible] noncomputable def ec27162_4222_1_555 :
    (A D κ H c : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → Real :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec27162_4222_1_444 A D κ H c S) ec27162_4222_1_170

omit g in
@[reducible] noncomputable def ec27162_4222_1_557 :
    Nat :=
  ec27162_4222_1_539 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_4222_1_563 :
    Nat :=
  ec27162_4222_1_540 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_4222_1_576 :
    Nat :=
  ec27162_4222_1_539 ec27162_4222_1_51

omit g in
@[reducible] noncomputable def ec27162_4222_1_577 :
    Nat :=
  ec27162_4222_1_490 ec27162_4222_1_162

omit g in
@[reducible] noncomputable def ec27162_4222_1_581 :
    Nat :=
  Nat.add (nat_lit 0) ec27162_4222_1_557

omit g in
@[reducible] noncomputable def ec27162_4222_1_584 :
    Nat :=
  Nat.mul (nat_lit 70) ec27162_4222_1_557

omit g in
@[reducible] noncomputable def ec27162_4222_1_589 :
    Nat :=
  ec27162_4222_1_540 ec27162_4222_1_51

omit g in
@[reducible] noncomputable def ec27162_4222_1_590 :
    Nat :=
  Nat.mul (nat_lit 10000000000) ec27162_4222_1_563

omit g in
@[reducible] noncomputable def ec27162_4222_1_593 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec27162_4222_1_557

omit g in
@[reducible] noncomputable def ec27162_4222_1_598 :
    Nat :=
  ec27162_4222_1_9 ec27162_4222_1_549

omit g in
@[reducible] noncomputable def ec27162_4222_1_603 :
    Nat :=
  Nat.mul (nat_lit 2) ec27162_4222_1_576

omit g in
@[reducible] noncomputable def ec27162_4222_1_605 :
    Nat :=
  ec27162_4222_1_491 ec27162_4222_1_222

omit g in
@[reducible] noncomputable def ec27162_4222_1_606 :
    Nat :=
  Nat.mul (nat_lit 100) ec27162_4222_1_589

omit g in
@[reducible] noncomputable def ec27162_4222_1_612 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7922816249581759354560551321600) ec27162_4222_1_595

omit g in
@[reducible] noncomputable def ec27162_4222_1_622 :
    Nat :=
  ec27162_4222_1_539 ec27162_4222_1_90

omit g in
@[reducible] noncomputable def ec27162_4222_1_626 :
    Nat :=
  ec27162_4222_1_540 ec27162_4222_1_90

omit g in
@[reducible] noncomputable def ec27162_4222_1_630 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 1073725436163676093414)) ec27162_4222_1_581

omit g in
@[reducible] noncomputable def ec27162_4222_1_633 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7922816249581759354560551321600) ec27162_4222_1_612

omit g in
@[reducible] noncomputable def ec27162_4222_1_638 :
    Nat :=
  ec27162_4222_1_491 ec27162_4222_1_300

omit g in
@[reducible] noncomputable def ec27162_4222_1_640 :
    Nat :=
  ec27162_4222_1_540 ec27162_4222_1_160

omit g in
@[reducible] noncomputable def ec27162_4222_1_641 :
    Nat :=
  Nat.mul (nat_lit 65536) ec27162_4222_1_626

omit g in
@[reducible] noncomputable def ec27162_4222_1_643 :
    Nat :=
  ec27162_4222_1_539 ec27162_4222_1_160

omit g in
@[reducible] noncomputable def ec27162_4222_1_646 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 31691265003861060642072639897600) ec27162_4222_1_604

omit g in
@[reducible] noncomputable def ec27162_4222_1_648 :
    Nat :=
  ec27162_4222_1_490 ec27162_4222_1_300

omit g in
@[reducible] noncomputable def ec27162_4222_1_653 :
    (A D κ H c : Real) → (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) → Fintype.{0} (OAI.NumberTheory.Transcendence.PolyAction.Mon.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData.τ A D κ H c S) (@Nat.floor.{0} Real Real.semiring Real.partialOrder (@FloorRing.toFloorSemiring.{0} Real Real.instRing Real.linearOrder Real.instFloorRing) (OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.cut A))) :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ @OAI.NumberTheory.Transcendence.PolyAction.Mon.instFintypeOfFinite.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData.τ A D κ H c S) (@Nat.floor.{0} Real Real.semiring Real.partialOrder (@FloorRing.toFloorSemiring.{0} Real Real.instRing Real.linearOrder Real.instFloorRing) (OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.cut A)) (@Finite.of_fintype.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData.τ A D κ H c S) (ec27162_4222_1_140 A D κ H c S))

omit g in
@[reducible] noncomputable def ec27162_4222_1_658 :
    Nat :=
  ec27162_4222_1_491 ec27162_4222_1_378

omit g in
@[reducible] noncomputable def ec27162_4222_1_664 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 31691265003861060642072639897600) ec27162_4222_1_646

omit g in
@[reducible] noncomputable def ec27162_4222_1_665 :
    Nat :=
  Nat.add ec27162_4222_1_428 ec27162_4222_1_431

omit g in
@[reducible] noncomputable def ec27162_4222_1_667 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7922816249581759354560551321600) ec27162_4222_1_633

omit g in
@[reducible] noncomputable def ec27162_4222_1_668 :
    Nat :=
  ec27162_4222_1_539 ec27162_4222_1_245

omit g in
@[reducible] noncomputable def ec27162_4222_1_669 :
    Nat :=
  ec27162_4222_1_540 ec27162_4222_1_245

omit g in
@[reducible] noncomputable def ec27162_4222_1_671 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_4222_1_664

omit g in
@[reducible] noncomputable def ec27162_4222_1_674 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_4222_1_664

omit g in
@[reducible] noncomputable def ec27162_4222_1_675 :
    Nat :=
  ec27162_4222_1_490 ec27162_4222_1_408

omit g in
@[reducible] noncomputable def ec27162_4222_1_678 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7922816249581759354560551321600) ec27162_4222_1_667

omit g in
@[reducible] noncomputable def ec27162_4222_1_680 :
    Nat :=
  ec27162_4222_1_539 ec27162_4222_1_323

omit g in
@[reducible] noncomputable def ec27162_4222_1_683 :
    Nat :=
  ec27162_4222_1_491 ec27162_4222_1_408

omit g in
@[reducible] noncomputable def ec27162_4222_1_684 :
    Nat :=
  ec27162_4222_1_674 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_4222_1_686 :
    Nat :=
  Nat.mul (nat_lit 3) ec27162_4222_1_658

omit g in
@[reducible] noncomputable def ec27162_4222_1_693 :
    Nat :=
  ec27162_4222_1_540 ec27162_4222_1_323

omit g in
@[reducible] noncomputable def ec27162_4222_1_694 :
    Nat :=
  ec27162_4222_1_671 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_4222_1_708 :
    Nat :=
  ec27162_4222_1_540 ec27162_4222_1_358

omit g in
@[reducible] noncomputable def ec27162_4222_1_711 :
    Nat :=
  ec27162_4222_1_539 ec27162_4222_1_358

omit g in
@[reducible] noncomputable def ec27162_4222_1_712 :
    Nat :=
  ec27162_4222_1_674 ec27162_4222_1_46

omit g in
@[reducible] noncomputable def ec27162_4222_1_714 :
    Nat :=
  Nat.mul (nat_lit 70) ec27162_4222_1_684

omit g in
@[reducible] noncomputable def ec27162_4222_1_715 :
    Nat :=
  ec27162_4222_1_491 ec27162_4222_1_436

omit g in
@[reducible] noncomputable def ec27162_4222_1_716 :
    Nat :=
  ec27162_4222_1_490 ec27162_4222_1_436

omit g in
@[reducible] noncomputable def ec27162_4222_1_717 :
    Nat :=
  Nat.mul (nat_lit 65536) ec27162_4222_1_693

omit g in
@[reducible] noncomputable def ec27162_4222_1_723 :
    Nat :=
  Nat.add (nat_lit 0) ec27162_4222_1_684

omit g in
@[reducible] noncomputable def ec27162_4222_1_725 :
    Nat :=
  Nat.mul (nat_lit 18446744073709551616) ec27162_4222_1_694

omit g in
@[reducible] noncomputable def ec27162_4222_1_727 :
    Nat :=
  ec27162_4222_1_671 ec27162_4222_1_46

omit g in
@[reducible] noncomputable def ec27162_4222_1_728 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec27162_4222_1_684

omit g in
@[reducible] noncomputable def ec27162_4222_1_733 :
    (A D κ H c : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → Real :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec27162_4222_1_466 A D κ H c S) (ec27162_4222_1_446 A)

omit g in
@[reducible] noncomputable def ec27162_4222_1_751 :
    Nat :=
  ec27162_4222_1_540 ec27162_4222_1_403

omit g in
@[reducible] noncomputable def ec27162_4222_1_755 :
    Nat :=
  ec27162_4222_1_491 ec27162_4222_1_450

omit g in
@[reducible] noncomputable def ec27162_4222_1_756 :
    Nat :=
  ec27162_4222_1_671 ec27162_4222_1_82

omit g in
@[reducible] noncomputable def ec27162_4222_1_757 :
    Nat :=
  ec27162_4222_1_674 ec27162_4222_1_82

omit g in
@[reducible] noncomputable def ec27162_4222_1_758 :
    Nat :=
  ec27162_4222_1_539 ec27162_4222_1_403

omit g in
@[reducible] noncomputable def ec27162_4222_1_770 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 7922816250965265149737739223039)) ec27162_4222_1_723

omit g in
@[reducible] noncomputable def ec27162_4222_1_774 :
    Nat :=
  ec27162_4222_1_671 ec27162_4222_1_123

omit g in
@[reducible] noncomputable def ec27162_4222_1_775 :
    Nat :=
  Nat.mul (nat_lit 65536) ec27162_4222_1_751

omit g in
@[reducible] noncomputable def ec27162_4222_1_776 :
    Nat :=
  ec27162_4222_1_540 ec27162_4222_1_424

omit g in
@[reducible] noncomputable def ec27162_4222_1_777 :
    Nat :=
  ec27162_4222_1_539 ec27162_4222_1_424

omit g in
@[reducible] noncomputable def ec27162_4222_1_784 :
    Nat :=
  Nat.mul (nat_lit 100) ec27162_4222_1_756

omit g in
@[reducible] noncomputable def ec27162_4222_1_785 :
    Nat :=
  ec27162_4222_1_674 ec27162_4222_1_123

omit g in
@[reducible] noncomputable def ec27162_4222_1_791 :
    Nat :=
  Nat.mul (nat_lit 3) ec27162_4222_1_757

omit g in
theorem ec27162_4222_1_794 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec27162_4222_1_88 ec27162_4222_1_681 ec27162_4222_1_88 ec27162_4222_1_681 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 680) ec27162_4222_1_88 ec27162_4222_1_681

omit g in
theorem ec27162_4222_1_796 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec27162_4222_1_88 ec27162_4222_1_681 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec27162_4222_1_88 ec27162_4222_1_681) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_4222_1_88 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 680) ec27162_4222_1_88 ec27162_4222_1_681

omit g in
theorem ec27162_4222_1_802 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec27162_4222_1_88 ec27162_4222_1_681 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec27162_4222_1_88 ec27162_4222_1_681) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_4222_1_88 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 680) ec27162_4222_1_88 ec27162_4222_1_681

omit g in
@[reducible] noncomputable def ec27162_4222_1_807 :
    Nat :=
  ec27162_4222_1_540 ec27162_4222_1_456

omit g in
theorem ec27162_4222_1_810 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec27162_4222_1_793 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec27162_4222_1_793 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec27162_4222_1_793

omit g in
theorem ec27162_4222_1_813 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec27162_4222_1_793 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec27162_4222_1_793 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec27162_4222_1_793

omit g in
@[reducible] noncomputable def ec27162_4222_1_814 :
    Nat :=
  ec27162_4222_1_671 ec27162_4222_1_249

omit g in
@[reducible] noncomputable def ec27162_4222_1_816 :
    Nat :=
  ec27162_4222_1_674 ec27162_4222_1_249

omit g in
@[reducible] noncomputable def ec27162_4222_1_817 :
    Nat :=
  ec27162_4222_1_539 ec27162_4222_1_456

omit g in
@[reducible] noncomputable def ec27162_4222_1_824 :
    Nat :=
  ec27162_4222_1_674 ec27162_4222_1_270

omit g in
@[reducible] noncomputable def ec27162_4222_1_826 :
    Nat :=
  ec27162_4222_1_540 ec27162_4222_1_473

omit g in
@[reducible] noncomputable def ec27162_4222_1_830 :
    Nat :=
  ec27162_4222_1_671 ec27162_4222_1_270

omit g in
@[reducible] noncomputable def ec27162_4222_1_831 :
    Nat :=
  ec27162_4222_1_539 ec27162_4222_1_473

omit g in
@[reducible] noncomputable def ec27162_4222_1_846 :
    Nat :=
  ec27162_4222_1_674 ec27162_4222_1_349

omit g in
@[reducible] noncomputable def ec27162_4222_1_855 :
    Nat :=
  Nat.mul (nat_lit 4) ec27162_4222_1_830

omit g in
@[reducible] noncomputable def ec27162_4222_1_858 :
    Nat :=
  ec27162_4222_1_540 ec27162_4222_1_499

omit g in
@[reducible] noncomputable def ec27162_4222_1_859 :
    Nat :=
  ec27162_4222_1_671 ec27162_4222_1_349

omit g in
@[reducible] noncomputable def ec27162_4222_1_861 :
    Nat :=
  ec27162_4222_1_539 ec27162_4222_1_499

omit g in
@[reducible] noncomputable def ec27162_4222_1_863 :
    Nat :=
  Nat.add ec27162_4222_1_360 ec27162_4222_1_665

omit g in
@[reducible] noncomputable def ec27162_4222_1_868 :
    Nat :=
  ec27162_4222_1_674 ec27162_4222_1_393

omit g in
@[reducible] noncomputable def ec27162_4222_1_872 :
    Nat :=
  ec27162_4222_1_671 ec27162_4222_1_393

omit g in
@[reducible] noncomputable def ec27162_4222_1_878 :
    Nat :=
  ec27162_4222_1_9 ec27162_4222_1_863

omit g in
@[reducible] noncomputable def ec27162_4222_1_881 :
    Nat :=
  ec27162_4222_1_674 ec27162_4222_1_427

omit g in
@[reducible] noncomputable def ec27162_4222_1_886 :
    Nat :=
  ec27162_4222_1_671 ec27162_4222_1_427

omit g in
@[reducible] noncomputable def ec27162_4222_1_903 :
    Nat :=
  ec27162_4222_1_674 ec27162_4222_1_449

omit g in
@[reducible] noncomputable def ec27162_4222_1_906 :
    Nat :=
  ec27162_4222_1_671 ec27162_4222_1_449

omit g in
@[reducible] noncomputable def ec27162_4222_1_918 :
    Nat :=
  ec27162_4222_1_671 ec27162_4222_1_480

omit g in
@[reducible] noncomputable def ec27162_4222_1_930 :
    Nat :=
  ec27162_4222_1_674 ec27162_4222_1_480

omit g in
@[reducible] noncomputable def ec27162_4222_1_941 :
    Nat :=
  Nat.add ec27162_4222_1_553 ec27162_4222_1_605

omit g in
@[reducible] noncomputable def ec27162_4222_1_947 :
    Nat :=
  ec27162_4222_1_674 ec27162_4222_1_496

omit g in
@[reducible] noncomputable def ec27162_4222_1_950 :
    Nat :=
  ec27162_4222_1_671 ec27162_4222_1_496

omit g in
@[reducible] noncomputable def ec27162_4222_1_958 :
    Nat :=
  ec27162_4222_1_671 ec27162_4222_1_533

omit g in
@[reducible] noncomputable def ec27162_4222_1_959 :
    Nat :=
  Nat.add ec27162_4222_1_606 ec27162_4222_1_584

omit g in
@[reducible] noncomputable def ec27162_4222_1_960 :
    Nat :=
  ec27162_4222_1_674 ec27162_4222_1_533

omit g in
@[reducible] noncomputable def ec27162_4222_1_966 :
    Nat :=
  Nat.add ec27162_4222_1_622 ec27162_4222_1_593

omit g in
@[reducible] noncomputable def ec27162_4222_1_967 :
    Nat :=
  ec27162_4222_1_41 ec27162_4222_1_941

omit g in
@[reducible] noncomputable def ec27162_4222_1_971 :
    Nat :=
  Nat.add ec27162_4222_1_577 ec27162_4222_1_638

omit g in
@[reducible] noncomputable def ec27162_4222_1_974 :
    Nat :=
  ec27162_4222_1_674 ec27162_4222_1_568

omit g in
@[reducible] noncomputable def ec27162_4222_1_975 :
    Nat :=
  ec27162_4222_1_671 ec27162_4222_1_568

omit g in
@[reducible] noncomputable def ec27162_4222_1_976 :
    Nat :=
  Nat.mul (nat_lit 65536) ec27162_4222_1_958

omit g in
@[reducible] noncomputable def ec27162_4222_1_982 :
    Nat :=
  ec27162_4222_1_27 ec27162_4222_1_959

omit g in
@[reducible] noncomputable def ec27162_4222_1_985 :
    Nat :=
  ec27162_4222_1_674 ec27162_4222_1_588

omit g in
@[reducible] noncomputable def ec27162_4222_1_986 :
    Nat :=
  Nat.add ec27162_4222_1_643 ec27162_4222_1_603

omit g in
@[reducible] noncomputable def ec27162_4222_1_987 :
    Nat :=
  ec27162_4222_1_671 ec27162_4222_1_588

omit g in
@[reducible] noncomputable def ec27162_4222_1_1000 :
    Nat :=
  ec27162_4222_1_4 ec27162_4222_1_971

omit g in
@[reducible] noncomputable def ec27162_4222_1_1004 :
    Nat :=
  ec27162_4222_1_674 ec27162_4222_1_604

omit g in
@[reducible] noncomputable def ec27162_4222_1_1009 :
    Nat :=
  ec27162_4222_1_671 ec27162_4222_1_646

omit g in
@[reducible] noncomputable def ec27162_4222_1_1011 :
    Nat :=
  ec27162_4222_1_674 ec27162_4222_1_646

omit g in
@[reducible] noncomputable def ec27162_4222_1_1014 :
    Nat :=
  Nat.add ec27162_4222_1_711 ec27162_4222_1_593

omit g in
@[reducible] noncomputable def ec27162_4222_1_1016 :
    Nat :=
  Nat.mul (nat_lit 65536) ec27162_4222_1_1009

omit g in
@[reducible] noncomputable def ec27162_4222_1_1049 :
    Nat :=
  Nat.add ec27162_4222_1_831 ec27162_4222_1_557

omit g in
@[reducible] noncomputable def ec27162_4222_1_1050 :
    Nat :=
  Nat.add ec27162_4222_1_708 ec27162_4222_1_668

omit g in
@[reducible] noncomputable def ec27162_4222_1_1054 :
    Nat :=
  Nat.add ec27162_4222_1_590 ec27162_4222_1_817

omit g in
@[reducible] noncomputable def ec27162_4222_1_1056 :
    Nat :=
  Nat.add ec27162_4222_1_683 ec27162_4222_1_686

omit g in
@[reducible] noncomputable def ec27162_4222_1_1068 :
    Nat :=
  ec27162_4222_1_38 ec27162_4222_1_1054

omit g in
@[reducible] noncomputable def ec27162_4222_1_1073 :
    Nat :=
  ec27162_4222_1_40 ec27162_4222_1_1050

omit g in
@[reducible] noncomputable def ec27162_4222_1_1079 :
    Nat :=
  Nat.add ec27162_4222_1_861 ec27162_4222_1_593

omit g in
@[reducible] noncomputable def ec27162_4222_1_1080 :
    Nat :=
  Nat.add ec27162_4222_1_715 ec27162_4222_1_715

omit g in
@[reducible] noncomputable def ec27162_4222_1_1082 :
    Nat :=
  Nat.add ec27162_4222_1_680 ec27162_4222_1_758

omit g in
@[reducible] noncomputable def ec27162_4222_1_1085 :
    Nat :=
  Nat.add ec27162_4222_1_807 ec27162_4222_1_668

omit g in
@[reducible] noncomputable def ec27162_4222_1_1086 :
    Nat :=
  Nat.add ec27162_4222_1_716 ec27162_4222_1_755

omit g in
@[reducible] noncomputable def ec27162_4222_1_1091 :
    Nat :=
  Nat.add ec27162_4222_1_598 ec27162_4222_1_878

omit g in
@[reducible] noncomputable def ec27162_4222_1_1094 :
    Nat :=
  Nat.add ec27162_4222_1_784 ec27162_4222_1_714

omit g in
@[reducible] noncomputable def ec27162_4222_1_1095 :
    Nat :=
  Nat.add ec27162_4222_1_669 ec27162_4222_1_831

omit g in
@[reducible] noncomputable def ec27162_4222_1_1097 :
    Nat :=
  ec27162_4222_1_38 ec27162_4222_1_1085

omit g in
@[reducible] noncomputable def ec27162_4222_1_1098 :
    Nat :=
  ec27162_4222_1_52 ec27162_4222_1_1086

omit g in
@[reducible] noncomputable def ec27162_4222_1_1104 :
    Nat :=
  ec27162_4222_1_10 ec27162_4222_1_1095

omit g in
@[reducible] noncomputable def ec27162_4222_1_1105 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 12884901887)) ec27162_4222_1_1094

omit g in
@[reducible] noncomputable def ec27162_4222_1_1111 :
    Nat :=
  Nat.add ec27162_4222_1_774 ec27162_4222_1_816

omit g in
@[reducible] noncomputable def ec27162_4222_1_1115 :
    Nat :=
  Nat.add ec27162_4222_1_826 ec27162_4222_1_777

omit g in
@[reducible] noncomputable def ec27162_4222_1_1118 :
    Nat :=
  ec27162_4222_1_40 ec27162_4222_1_1111

omit g in
@[reducible] noncomputable def ec27162_4222_1_1121 :
    Nat :=
  ec27162_4222_1_49 ec27162_4222_1_1115

omit g in
@[reducible] noncomputable def ec27162_4222_1_1124 :
    Nat :=
  Nat.add ec27162_4222_1_814 ec27162_4222_1_846

omit g in
@[reducible] noncomputable def ec27162_4222_1_1125 :
    Nat :=
  Nat.add ec27162_4222_1_906 ec27162_4222_1_712

omit g in
@[reducible] noncomputable def ec27162_4222_1_1128 :
    Nat :=
  Nat.add ec27162_4222_1_930 ec27162_4222_1_728

omit g in
@[reducible] noncomputable def ec27162_4222_1_1130 :
    Nat :=
  Nat.add ec27162_4222_1_725 ec27162_4222_1_930

omit g in
@[reducible] noncomputable def ec27162_4222_1_1131 :
    Nat :=
  Nat.add ec27162_4222_1_630 ec27162_4222_1_982

omit g in
@[reducible] noncomputable def ec27162_4222_1_1133 :
    Nat :=
  ec27162_4222_1_29 ec27162_4222_1_1125

omit g in
@[reducible] noncomputable def ec27162_4222_1_1134 :
    Nat :=
  ec27162_4222_1_40 ec27162_4222_1_1124

omit g in
@[reducible] noncomputable def ec27162_4222_1_1140 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 429496729574)) ec27162_4222_1_1130

omit g in
@[reducible] noncomputable def ec27162_4222_1_1142 :
    Nat :=
  Nat.add ec27162_4222_1_855 ec27162_4222_1_868

omit g in
@[reducible] noncomputable def ec27162_4222_1_1146 :
    Nat :=
  Nat.add ec27162_4222_1_785 ec27162_4222_1_947

omit g in
@[reducible] noncomputable def ec27162_4222_1_1148 :
    Nat :=
  ec27162_4222_1_14 ec27162_4222_1_1142

omit g in
@[reducible] noncomputable def ec27162_4222_1_1150 :
    Nat :=
  Nat.add ec27162_4222_1_872 ec27162_4222_1_881

omit g in
@[reducible] noncomputable def ec27162_4222_1_1152 :
    Nat :=
  Nat.add ec27162_4222_1_775 ec27162_4222_1_966

omit g in
@[reducible] noncomputable def ec27162_4222_1_1158 :
    Nat :=
  Nat.add ec27162_4222_1_1004 ec27162_4222_1_728

omit g in
@[reducible] noncomputable def ec27162_4222_1_1161 :
    Nat :=
  ec27162_4222_1_14 ec27162_4222_1_1150

omit g in
@[reducible] noncomputable def ec27162_4222_1_1162 :
    Nat :=
  ec27162_4222_1_40 ec27162_4222_1_1152

omit g in
@[reducible] noncomputable def ec27162_4222_1_1166 :
    Nat :=
  Nat.add ec27162_4222_1_648 ec27162_4222_1_1056

omit g in
@[reducible] noncomputable def ec27162_4222_1_1170 :
    Nat :=
  Nat.add ec27162_4222_1_717 ec27162_4222_1_1014

omit g in
@[reducible] noncomputable def ec27162_4222_1_1171 :
    Nat :=
  Nat.add ec27162_4222_1_776 ec27162_4222_1_986

omit g in
@[reducible] noncomputable def ec27162_4222_1_1175 :
    Nat :=
  Nat.add ec27162_4222_1_859 ec27162_4222_1_960

omit g in
@[reducible] noncomputable def ec27162_4222_1_1177 :
    Nat :=
  Nat.add ec27162_4222_1_824 ec27162_4222_1_974

omit g in
@[reducible] noncomputable def ec27162_4222_1_1178 :
    Nat :=
  ec27162_4222_1_4 ec27162_4222_1_1166

omit g in
@[reducible] noncomputable def ec27162_4222_1_1181 :
    Nat :=
  ec27162_4222_1_40 ec27162_4222_1_1170

omit g in
@[reducible] noncomputable def ec27162_4222_1_1183 :
    Nat :=
  ec27162_4222_1_49 ec27162_4222_1_1171

omit g in
@[reducible] noncomputable def ec27162_4222_1_1184 :
    Nat :=
  Nat.add ec27162_4222_1_641 ec27162_4222_1_1079

omit g in
@[reducible] noncomputable def ec27162_4222_1_1187 :
    Nat :=
  Nat.add ec27162_4222_1_1011 ec27162_4222_1_791

omit g in
@[reducible] noncomputable def ec27162_4222_1_1189 :
    Nat :=
  Nat.add ec27162_4222_1_918 ec27162_4222_1_903

omit g in
@[reducible] noncomputable def ec27162_4222_1_1190 :
    Nat :=
  Nat.add ec27162_4222_1_640 ec27162_4222_1_1082

omit g in
@[reducible] noncomputable def ec27162_4222_1_1192 :
    Nat :=
  ec27162_4222_1_40 ec27162_4222_1_1175

omit g in
@[reducible] noncomputable def ec27162_4222_1_1198 :
    Nat :=
  ec27162_4222_1_45 ec27162_4222_1_1184

omit g in
@[reducible] noncomputable def ec27162_4222_1_1199 :
    Nat :=
  ec27162_4222_1_29 ec27162_4222_1_1189

omit g in
@[reducible] noncomputable def ec27162_4222_1_1200 :
    Nat :=
  ec27162_4222_1_49 ec27162_4222_1_1190

omit g in
@[reducible] noncomputable def ec27162_4222_1_1203 :
    Nat :=
  Nat.add ec27162_4222_1_675 ec27162_4222_1_1080

omit g in
@[reducible] noncomputable def ec27162_4222_1_1206 :
    Nat :=
  ec27162_4222_1_4 ec27162_4222_1_1203

omit g in
theorem ec27162_4222_1_1218 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec27162_4222_1_88 ec27162_4222_1_681 ec27162_4222_1_48 ec27162_4222_1_268 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 680) ec27162_4222_1_88 ec27162_4222_1_681 ec27162_4222_1_48 ec27162_4222_1_475 ec27162_4222_1_268 ec27162_4222_1_794

omit g in
@[reducible] noncomputable def ec27162_4222_1_1222 :
    Nat :=
  Nat.add ec27162_4222_1_858 ec27162_4222_1_1049

omit g in
@[reducible] noncomputable def ec27162_4222_1_1226 :
    Nat :=
  ec27162_4222_1_45 ec27162_4222_1_1222

omit g in
@[reducible] noncomputable def ec27162_4222_1_1229 :
    Nat :=
  Nat.add ec27162_4222_1_1000 ec27162_4222_1_967

omit g in
@[reducible] noncomputable def ec27162_4222_1_1231 :
    Nat :=
  Nat.add ec27162_4222_1_985 ec27162_4222_1_985

omit g in
@[reducible] noncomputable def ec27162_4222_1_1233 :
    Nat :=
  Nat.add ec27162_4222_1_987 ec27162_4222_1_1004

omit g in
@[reducible] noncomputable def ec27162_4222_1_1234 :
    Nat :=
  Nat.add ec27162_4222_1_1118 ec27162_4222_1_770

omit g in
@[reducible] noncomputable def ec27162_4222_1_1235 :
    Nat :=
  ec27162_4222_1_5 ec27162_4222_1_1233

omit g in
@[reducible] noncomputable def ec27162_4222_1_1249 :
    Nat :=
  Nat.add ec27162_4222_1_727 ec27162_4222_1_1187

omit g in
@[reducible] noncomputable def ec27162_4222_1_1251 :
    Nat :=
  ec27162_4222_1_29 ec27162_4222_1_1249

omit g in
@[reducible] noncomputable def ec27162_4222_1_1252 :
    Nat :=
  Nat.add ec27162_4222_1_886 ec27162_4222_1_1146

omit g in
@[reducible] noncomputable def ec27162_4222_1_1258 :
    Nat :=
  ec27162_4222_1_40 ec27162_4222_1_1252

omit g in
@[reducible] noncomputable def ec27162_4222_1_1261 :
    Nat :=
  Nat.add ec27162_4222_1_976 ec27162_4222_1_1128

omit g in
@[reducible] noncomputable def ec27162_4222_1_1265 :
    Nat :=
  ec27162_4222_1_45 ec27162_4222_1_1261

omit g in
@[reducible] noncomputable def ec27162_4222_1_1268 :
    Nat :=
  Nat.add ec27162_4222_1_1104 ec27162_4222_1_1068

omit g in
@[reducible] noncomputable def ec27162_4222_1_1281 :
    Nat :=
  Nat.add ec27162_4222_1_950 ec27162_4222_1_1177

omit g in
@[reducible] noncomputable def ec27162_4222_1_1282 :
    Nat :=
  ec27162_4222_1_40 ec27162_4222_1_1281

omit g in
@[reducible] noncomputable def ec27162_4222_1_1290 :
    Nat :=
  Nat.add ec27162_4222_1_1016 ec27162_4222_1_1158

omit g in
@[reducible] noncomputable def ec27162_4222_1_1291 :
    Nat :=
  ec27162_4222_1_37 ec27162_4222_1_1290

omit g in
@[reducible] noncomputable def ec27162_4222_1_1292 :
    Nat :=
  Nat.add ec27162_4222_1_1097 ec27162_4222_1_1131

omit g in
@[reducible] noncomputable def ec27162_4222_1_1296 :
    Nat :=
  Nat.add ec27162_4222_1_1105 ec27162_4222_1_1134

omit g in
theorem ec27162_4222_1_1300 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → @LE.le.{0} Real Real.instLE ec27162_4222_1_193 (OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.cut A) :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_4222_1_221 A (OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.cut A) (ec27162_4222_1_221 ec27162_4222_1_672 A (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe ec27162_4222_1_672 ec27162_4222_1_193 ec27162_4222_1_1052) (ec27162_4222_1_216 A D κ H c B K g)) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.cut_ge A)

omit g in
@[reducible] noncomputable def ec27162_4222_1_1309 :
    Nat :=
  Nat.add ec27162_4222_1_975 ec27162_4222_1_1231

omit g in
@[reducible] noncomputable def ec27162_4222_1_1311 :
    Nat :=
  ec27162_4222_1_40 ec27162_4222_1_1309

omit g in
@[reducible] noncomputable def ec27162_4222_1_1318 :
    Nat :=
  Nat.add ec27162_4222_1_1121 ec27162_4222_1_1181

omit g in
@[reducible] noncomputable def ec27162_4222_1_1328 :
    Nat :=
  Nat.add ec27162_4222_1_1161 ec27162_4222_1_1199

omit g in
@[reducible] noncomputable def ec27162_4222_1_1329 :
    Nat :=
  Nat.add ec27162_4222_1_1198 ec27162_4222_1_1162

omit g in
@[reducible] noncomputable def ec27162_4222_1_1333 :
    Nat :=
  Nat.add ec27162_4222_1_1200 ec27162_4222_1_1183

omit g in
@[reducible] noncomputable def ec27162_4222_1_1337 :
    Nat :=
  Nat.add ec27162_4222_1_1178 ec27162_4222_1_1206

omit g in
@[reducible] noncomputable def ec27162_4222_1_1338 :
    Nat :=
  Nat.add ec27162_4222_1_1235 ec27162_4222_1_1133

omit g in
@[reducible] noncomputable def ec27162_4222_1_1345 :
    Nat :=
  Nat.add ec27162_4222_1_1073 ec27162_4222_1_1268

omit g in
@[reducible] noncomputable def ec27162_4222_1_1362 :
    Nat :=
  Nat.add ec27162_4222_1_1148 ec27162_4222_1_1251

omit g in
@[reducible] noncomputable def ec27162_4222_1_1379 :
    Nat :=
  Nat.add ec27162_4222_1_1258 ec27162_4222_1_1192

omit g in
@[reducible] noncomputable def ec27162_4222_1_1389 :
    Nat :=
  Nat.add ec27162_4222_1_1098 ec27162_4222_1_1337

omit g in
@[reducible] noncomputable def ec27162_4222_1_1393 :
    Nat :=
  Nat.add ec27162_4222_1_1234 ec27162_4222_1_1296

omit g in
@[reducible] noncomputable def ec27162_4222_1_1399 :
    Nat :=
  Nat.add ec27162_4222_1_1226 ec27162_4222_1_1318

omit g in
@[reducible] noncomputable def ec27162_4222_1_1403 :
    Nat :=
  Nat.add ec27162_4222_1_1265 ec27162_4222_1_1291

omit g in
@[reducible] noncomputable def ec27162_4222_1_1407 :
    Nat :=
  Nat.add ec27162_4222_1_1140 ec27162_4222_1_1362

omit g in
@[reducible] noncomputable def ec27162_4222_1_1412 :
    Nat :=
  Nat.add ec27162_4222_1_1282 ec27162_4222_1_1311

omit g in
@[reducible] noncomputable def ec27162_4222_1_1446 :
    Nat :=
  Nat.add ec27162_4222_1_1292 ec27162_4222_1_1345

omit g in
@[reducible] noncomputable def ec27162_4222_1_1452 :
    Nat :=
  Nat.add ec27162_4222_1_1329 ec27162_4222_1_1333

omit g in
@[reducible] noncomputable def ec27162_4222_1_1458 :
    Nat :=
  Nat.add ec27162_4222_1_1328 ec27162_4222_1_1379

omit g in
@[reducible] noncomputable def ec27162_4222_1_1468 :
    Nat :=
  Nat.add ec27162_4222_1_1412 ec27162_4222_1_1338

omit g in
@[reducible] noncomputable def ec27162_4222_1_1492 :
    Nat :=
  Nat.add ec27162_4222_1_1403 ec27162_4222_1_1407

omit g in
@[reducible] noncomputable def ec27162_4222_1_1498 :
    Nat :=
  Nat.add ec27162_4222_1_1399 ec27162_4222_1_1452

omit g in
@[reducible] noncomputable def ec27162_4222_1_1501 :
    Nat :=
  Nat.add ec27162_4222_1_1393 ec27162_4222_1_1458

omit g in
@[reducible] noncomputable def ec27162_4222_1_1529 :
    Nat :=
  Nat.add ec27162_4222_1_1468 ec27162_4222_1_1492

end Setup

/-! ## Target -/

/-! ## Lift -/

end OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_TargetDigits
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Signed digits for the target

The digit base `θ` is itself a coordinate. We record degree bounds both
including and excluding this coordinate. Adjusting the units digit gives
exact equality on lifts.

The signed representation adapts `OAI.NumberTheory.ABC.Rational.ProbesDigits`
and uses the decoding and degree estimates of the bounded-degree Jacobian argument.
-/

noncomputable section
namespace OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing

open OAI.NumberTheory.ABC.Witt MvPolynomial OAI.NumberTheory.ABC.Rational.Probes
open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm
open Real (exp log)

namespace Augmented

variable {B K H : ℝ}

/-! ## Bounds -/

variable (g : Scale B K H)
include g

omit g in
theorem ec48127_4810_1_554 :
    ∀ (B K : Real), Not (@LE.le.{0} Real Real.instLE (ec48127_4810_1_203 B K) (ec48127_4810_1_23 K)) → @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec48127_4810_1_23 K)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec48127_4810_1_529 B K)) :=
  fun (B K : Real) (h : Not (@LE.le.{0} Real Real.instLE (ec48127_4810_1_203 B K) (ec48127_4810_1_23 K))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLt Bool.false (ec48127_4810_1_23 K) (ec48127_4810_1_529 B K) (ec48127_4810_1_553 B K h) (ec48127_4810_1_28 K)

/-! ## Target -/

/-! ## Lift -/

end Augmented

end OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_TargetSplitting
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldQ _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instIntCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece
attribute [-simp] _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Degree and energy bounds for division by a base power

Divide by the `L`-th power of `basePower` in the digit base coordinate.
The degree away from the base ignores this coordinate. Together with the
energy bound, it controls the degree of the remainder because high powers
in the base slot have been removed.

We adjust the term at the threshold to make the remainder vanish at the target.
-/

noncomputable section
namespace OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing

open OAI.NumberTheory.ABC.Witt MvPolynomial

variable {s p : ℕ} {ι : Type} {D E D' E' : ℝ}

namespace DegreeEnergyBounds

/-! ## Splitting -/

variable [NeZero s]

local notation "R" => WP (Option ι) s (ZMod p)
local notation "θ" => basePower p s (ι := Option ι) none

/-- Split at threshold `L` with remainder zero at the target. -/
lemma split [Fact p.Prime] {f : R} (h : DegreeEnergyBounds D E f)
    (ha : Deg (scaledWt p away) (E * lastWeight p s) f) (hd : 0 ≤ D) (he : 0 ≤ E) (L : ℕ)
    {x : Option ι → ℤ} (hx : (x none : ZMod p) ≠ 0) :
    ∃ r q : R, DegreeEnergyBounds (L + (E + E)) E r ∧ DegreeEnergyBounds D E q ∧
      waeval (center p s x) r = 0 ∧ f = r + θ ^ L * q := by
  obtain ⟨r, q, hr, hq, eq⟩ := divide h ha L
  let c := waeval (center p s x) r / (x none : ZMod p) ^ L
  refine ⟨r - C c * θ ^ L, q + C c, hr.sub ?_, hq.add ?_, ?_, ?_⟩
  · have cost : DegreeEnergyBounds L 0 (C c * θ ^ L) := by
      refine ⟨((deg_basePower _ _ _).pow L).C_mul _, ?_⟩
      simpa [energy] using ((deg_basePower_of_weight p s (energy p) (ι := Option ι) none).pow L).C_mul c
    exact cost.mono (le_add_of_nonneg_right (add_nonneg he he)) he
  · exact ⟨Deg.C (by positivity), Deg.C (by positivity)⟩
  · rw [map_sub, map_mul, map_pow, eval_basePower]
    simp [c, pow_ne_zero L hx]
  · rw [eq, mul_add, mul_comm _ (C c)]
    abel

end DegreeEnergyBounds
end OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_SingleTargetGluing
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Single-target gluing

We choose the scales explicitly so the short-row construction and subsequent
correction turn any seed into a witness of `Obstruction.JetAgreement`.
-/

namespace OAI.NumberTheory.EffectiveVojta.Jacobian
open Gluing
open Real (exp)

theorem ec30303_784_1_281 :
    ∀ (A c : Real), @Eq.{1} Real (ec30303_784_1_220 A c) (ec30303_784_1_230 A c) :=
  fun (A c : Real) ↦ @Eq.mpr.{0} (@Eq.{1} Real (ec30303_784_1_220 A c) (ec30303_784_1_230 A c)) (@Eq.{1} Real (ec30303_784_1_218 A c) (ec30303_784_1_230 A c)) (@id.{0} (@Eq.{1} Prop (@Eq.{1} Real (ec30303_784_1_220 A c) (ec30303_784_1_230 A c)) (@Eq.{1} Real (ec30303_784_1_218 A c) (ec30303_784_1_230 A c))) (ec30303_784_1_158 (fun (_a : Nat) ↦ @Eq.{1} Real (ec30303_784_1_8 _a (ec30303_784_1_217 A c)) (ec30303_784_1_230 A c)) ec30303_784_1_38)) (@Eq.mpr.{0} (@Eq.{1} Real (ec30303_784_1_218 A c) (ec30303_784_1_230 A c)) (@Eq.{1} Real (ec30303_784_1_226 A c) (ec30303_784_1_230 A c)) (@id.{0} (@Eq.{1} Prop (@Eq.{1} Real (ec30303_784_1_218 A c) (ec30303_784_1_230 A c)) (@Eq.{1} Real (ec30303_784_1_226 A c) (ec30303_784_1_230 A c))) (@ec30303_784_1_10 (ec30303_784_1_218 A c) (ec30303_784_1_226 A c) (fun (_a : Real) ↦ @Eq.{1} Real _a (ec30303_784_1_230 A c)) (ec30303_784_1_129 (ec30303_784_1_217 A c)))) (@Eq.mpr.{0} (@Eq.{1} Real (ec30303_784_1_226 A c) (ec30303_784_1_230 A c)) (@Eq.{1} Real (ec30303_784_1_230 A c) (ec30303_784_1_230 A c)) (@id.{0} (@Eq.{1} Prop (@Eq.{1} Real (ec30303_784_1_226 A c) (ec30303_784_1_230 A c)) (@Eq.{1} Real (ec30303_784_1_230 A c) (ec30303_784_1_230 A c))) (@ec30303_784_1_10 (ec30303_784_1_224 A c) (ec30303_784_1_228 A c) (fun (_a : Real) ↦ @Eq.{1} Real (ec30303_784_1_41 _a) (ec30303_784_1_230 A c)) (ec30303_784_1_75 (ec30303_784_1_217 A c)))) (@Eq.refl.{1} Real (ec30303_784_1_230 A c))))

end OAI.NumberTheory.EffectiveVojta.Jacobian
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_SimulationPrimes
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Choosing simulation primes

The Chebyshev estimate in `OAI.NumberTheory.Transcendence.MumfordTate.D.Collision`
gives enough primes in the prescribed logarithmic interval even after removing
the prime factors of the exceptional integer.
-/

namespace OAI.NumberTheory.EffectiveVojta.Obstruction.Probe

open Real Finset Function

@[reducible] noncomputable def ec99356_1262_1_165 :
    Nat :=
  ec99356_1262_1_76 ec99356_1262_1_24

@[reducible] noncomputable def ec99356_1262_1_166 :
    Nat :=
  ec99356_1262_1_103 (nat_lit 1)

theorem ec99356_1262_1_543 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 34068) ec99356_1262_1_86 ec99356_1262_1_389 ec99356_1262_1_48 ec99356_1262_1_290 :=
  ec99356_1262_1_421 ec99356_1262_1_48 ec99356_1262_1_167 ec99356_1262_1_290 ec99356_1262_1_422

end OAI.NumberTheory.EffectiveVojta.Obstruction.Probe
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_TransportParameters
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk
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

@[reducible] noncomputable def ec74239_1292_1_38 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) ec74239_1292_1_20

@[reducible] noncomputable def ec74239_1292_1_39 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 400000002640) ec74239_1292_1_17

@[reducible] noncomputable def ec74239_1292_1_51 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 400000002640) ec74239_1292_1_39

@[reducible] noncomputable def ec74239_1451_1_129 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec74239_1451_1_127

@[reducible] noncomputable def ec74239_1451_1_131 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec74239_1451_1_127

namespace Setup

variable {P}

@[reducible] noncomputable def ec74239_2838_1_81 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec74239_2838_1_71

end Setup

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end
end


