-- Prove2me | Definitions.hex_87.hex_c8.Def_OAIQ844VE094
-- name    : OAIQ844VE094
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T17:24:10.333673+00:00
-- url     : https://prove2.me/theorems/87c835f9-b08a-5aa2-aabb-f574cae596ed
-- title:
--   Definitions bundle OAIQ844VE094 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 283 declarations of OpenAI's Lean: 254 definitions and 29 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup.ec27162_3608_1_128`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup.ec27162_3608_1_59`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup.ec27162_3608_1_65`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup.ec27162_3608_1_66`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup.ec27162_3608_1_95`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup.ec27162_4222_1_1006`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup.ec27162_4222_1_1013`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup.ec27162_4222_1_1031`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup.ec27162_4222_1_1032`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup.ec27162_4222_1_1051`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup.ec27162_4222_1_1053`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup.ec27162_4222_1_1055`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup.ec27162_4222_1_1058`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup.ec27162_4222_1_1065`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup.ec27162_4222_1_1075`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup.ec27162_4222_1_1078`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup.ec27162_4222_1_1081`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup.ec27162_4222_1_1084`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup.ec27162_4222_1_1087`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup.ec27162_4222_1_1088`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup.ec27162_4222_1_1092`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup.ec27162_4222_1_1093`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup.ec27162_4222_1_1099`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup.ec27162_4222_1_1100`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup.ec27162_4222_1_1103`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup.ec27162_4222_1_1106`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup.ec27162_4222_1_1108`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup.ec27162_4222_1_1113`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup.ec27162_4222_1_1114`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup.ec27162_4222_1_1119`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup.ec27162_4222_1_1122`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup.ec27162_4222_1_1129`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup.ec27162_4222_1_1145`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup.ec27162_4222_1_1154`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup.ec27162_4222_1_1157`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup.ec27162_4222_1_116`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup.ec27162_4222_1_1163`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup.ec27162_4222_1_1165`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup.ec27162_4222_1_1167`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup.ec27162_4222_1_1168` and 214 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Jacobian_GluingCorrection`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/GluingCorrection.lean), [`EffectiveVojta_Jacobian_ShortRows`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/ShortRows.lean), [`EffectiveVojta_Obstruction_HighPrecisionTransport`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/HighPrecisionTransport.lean), [`EffectiveVojta_Obstruction_NetworkExistence`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/NetworkExistence.lean), [`EffectiveVojta_Obstruction_ProbeScales`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/ProbeScales.lean), [`EffectiveVojta_Obstruction_SimulationPrimes`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/SimulationPrimes.lean), [`EffectiveVojta_Obstruction_TransportParameters`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/TransportParameters.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE056`, `OAIQ844VE058`, `OAIQ844VE061`, `OAIQ844VE062`, `OAIQ844VE063`, `OAIQ844VE068`, `OAIQ844VE069` and `OAIQ844VE071` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE119` and `OAIQ844VE120`.
-- source:
--   OpenAI, Vojta's conjecture and strong Bombieri-Lang, OpenAI Math Release, December 11, 2026, https://github.com/openai/math (result family 383; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/NumberTheory at commit 0a7d702

import Lean
import Mathlib.Algebra.BigOperators.Expect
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
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.Roots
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
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Card
import Mathlib.Data.Sym.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.Units
import Mathlib.FieldTheory.Perfect
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Gershgorin
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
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
import Mathlib.NumberTheory.Chebyshev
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
import Mathlib.RingTheory.Polynomial.Basic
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
import Definitions.hex_d1.hex_55.Def_OAIQ844VE063
import Definitions.hex_f3.hex_e4.Def_OAIQ844VE068
import Definitions.hex_9e.hex_db.Def_OAIQ844VE069
import Definitions.hex_92.hex_07.Def_OAIQ844VE071

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_GluingCorrection
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0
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

variable {p : ℕ}
  [Fact p.Prime]

/-! ## Digit substitution -/

/-! ## Degree and energy bounds -/

variable (g : Scale B K H)
include g

section

omit g [Fact p.Prime] in
theorem ec73929_3569_1_227 :
    ∀ (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec73929_3569_1_117 B) ec73929_3569_1_131) (ec73929_3569_1_117 B) Bool.false (nat_lit 1) (nat_lit 2) :=
  fun (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.right (ec73929_3569_1_117 B) ec73929_3569_1_131 Bool.false (nat_lit 1) (nat_lit 2) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.inv ec73929_3569_1_124 Bool.false (nat_lit 2) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 2)))

end

omit g [Fact p.Prime] in
theorem ec73929_4902_1_657 :
    @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec73929_4902_1_478) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 10000000000) (nat_lit 1)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.liftUnit Bool.false ec73929_4902_1_478 Bool.false (nat_lit 10000000000) (nat_lit 1) ec73929_4902_1_425

/-! ## Single correction -/

/-! ## Correcting -/

end Augmented

end OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_ShortRows
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk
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
@[reducible] noncomputable def ec27162_3608_1_59 :
    Nat :=
  ec27162_3608_1_43 ec27162_3608_1_1

omit g in
@[reducible] noncomputable def ec27162_3608_1_65 :
    Nat :=
  ec27162_3608_1_43 ec27162_3608_1_22

omit g in
@[reducible] noncomputable def ec27162_3608_1_66 :
    Nat :=
  Nat.add (nat_lit 0) ec27162_3608_1_59

omit g in
@[reducible] noncomputable def ec27162_3608_1_95 :
    Nat :=
  Nat.add ec27162_3608_1_81 ec27162_3608_1_65

omit g in
@[reducible] noncomputable def ec27162_3608_1_128 :
    Nat :=
  Nat.add ec27162_3608_1_66 ec27162_3608_1_95

omit g in
theorem ec27162_3608_1_284 :
    ∀ (A B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4294967295718122239800) ec27162_3608_1_99 (ec27162_3608_1_252 A B)) (ec27162_3608_1_6 A) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_3608_1_99 ec27162_3608_1_80) :=
  fun (A B : Real) ↦ ec27162_3608_1_258 A B ec27162_3608_1_80 (ec27162_3608_1_6 A) (ec27162_3608_1_233 A) (ec27162_3608_1_282 A B)

omit g in
theorem ec27162_3608_1_290 :
    ∀ (A B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4294967295718122239800) ec27162_3608_1_99 (ec27162_3608_1_252 A B)) (ec27162_3608_1_71 A) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_3608_1_99 ec27162_3608_1_77) :=
  fun (A B : Real) ↦ ec27162_3608_1_258 A B ec27162_3608_1_77 (ec27162_3608_1_71 A) (ec27162_3608_1_230 A) (ec27162_3608_1_286 A B)

omit g in
theorem ec27162_3608_1_291 :
    ∀ (A B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4294967295718122239800) ec27162_3608_1_99 (ec27162_3608_1_252 A B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec27162_3608_1_71 A)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_3608_1_99 ec27162_3608_1_77) :=
  fun (A B : Real) ↦ ec27162_3608_1_256 A B ec27162_3608_1_77 (ec27162_3608_1_71 A) (ec27162_3608_1_230 A) (ec27162_3608_1_286 A B)

omit g in
theorem ec27162_3608_1_293 :
    ∀ (A B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_3608_1_255 A B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec27162_3608_1_71 A))) (Nat.mul (nat_lit 65536) ec27162_3608_1_144) :=
  fun (A B : Real) ↦ ec27162_3608_1_260 A B (ec27162_3608_1_71 A) ec27162_3608_1_144 (nat_lit 65536) (ec27162_3608_1_291 A B)

omit g in
theorem ec27162_3608_1_294 :
    ∀ (A B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_3608_1_255 A B) (ec27162_3608_1_6 A) ec27162_3608_1_149 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_3608_1_255 A B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec27162_3608_1_71 A) (ec27162_3608_1_6 A)) (Nat.add ec27162_3608_1_146 ec27162_3608_1_149) :=
  fun (A B : Real) ↦ ec27162_3608_1_266 A B (ec27162_3608_1_71 A) (ec27162_3608_1_6 A) ec27162_3608_1_146 ec27162_3608_1_149 (ec27162_3608_1_290 A B)

omit g in
theorem ec27162_3608_1_296 :
    ∀ (A B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4294967295718122239800) ec27162_3608_1_99 (ec27162_3608_1_252 A B) ec27162_3608_1_70 (ec27162_3608_1_221 A) :=
  fun (A B : Real) ↦ ec27162_3608_1_257 A B ec27162_3608_1_70 (ec27162_3608_1_85 A) (ec27162_3608_1_221 A) (ec27162_3608_1_289 A B)

omit g in
theorem ec27162_3608_1_297 :
    ∀ (A B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4294967295718122239800) ec27162_3608_1_99 (ec27162_3608_1_252 A B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec27162_3608_1_85 A)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_3608_1_99 ec27162_3608_1_70) :=
  fun (A B : Real) ↦ ec27162_3608_1_256 A B ec27162_3608_1_70 (ec27162_3608_1_85 A) (ec27162_3608_1_221 A) (ec27162_3608_1_289 A B)

omit g in
theorem ec27162_3608_1_300 :
    ∀ (A B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_3608_1_255 A B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec27162_3608_1_68 A) ec27162_3608_1_40) ec27162_3608_1_186 → @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec27162_3608_1_71 A)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec27162_3608_1_68 A) ec27162_3608_1_40) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_3608_1_255 A B) (Nat.add ec27162_3608_1_150 ec27162_3608_1_186) Bool.true :=
  fun (A B : Real) ↦ ec27162_3608_1_264 A B (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec27162_3608_1_71 A)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec27162_3608_1_68 A) ec27162_3608_1_40) ec27162_3608_1_150 ec27162_3608_1_186 (ec27162_3608_1_293 A B)

omit g in
theorem ec27162_3608_1_302 :
    ∀ (A B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4294967295718122239800) ec27162_3608_1_99 (ec27162_3608_1_252 A B)) (ec27162_3608_1_68 A) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_3608_1_99 ec27162_3608_1_69) :=
  fun (A B : Real) ↦ ec27162_3608_1_258 A B ec27162_3608_1_69 (ec27162_3608_1_68 A) (ec27162_3608_1_206 A) (ec27162_3608_1_296 A B)

omit g in
theorem ec27162_3608_1_304 :
    ∀ (A B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_3608_1_255 A B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec27162_3608_1_71 A) (ec27162_3608_1_6 A)) ec27162_3608_1_197 → @Eq.{1} Real (ec27162_3608_1_85 A) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec27162_3608_1_71 A) (ec27162_3608_1_6 A)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_3608_1_255 A B) (Nat.add ec27162_3608_1_142 ec27162_3608_1_197) Bool.false :=
  fun (A B : Real) ↦ ec27162_3608_1_263 A B (ec27162_3608_1_85 A) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec27162_3608_1_71 A) (ec27162_3608_1_6 A)) ec27162_3608_1_142 ec27162_3608_1_197 (ec27162_3608_1_297 A B)

omit g in
theorem ec27162_3608_1_306 :
    ∀ (A B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_3608_1_255 A B) ec27162_3608_1_40 ec27162_3608_1_111 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_3608_1_255 A B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec27162_3608_1_68 A) ec27162_3608_1_40) (Nat.add ec27162_3608_1_139 ec27162_3608_1_111) :=
  fun (A B : Real) ↦ ec27162_3608_1_266 A B (ec27162_3608_1_68 A) ec27162_3608_1_40 ec27162_3608_1_139 ec27162_3608_1_111 (ec27162_3608_1_302 A B)

omit g in
theorem ec27162_3608_1_352 :
    ∀ (A B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_3608_1_255 A B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec27162_3608_1_71 A) (ec27162_3608_1_6 A)) (Nat.add ec27162_3608_1_146 ec27162_3608_1_149) :=
  fun (A B : Real) ↦ ec27162_3608_1_294 A B (ec27162_3608_1_284 A B)

omit g in
theorem ec27162_3608_1_385 :
    ∀ (A B : Real), @Eq.{1} Real (ec27162_3608_1_85 A) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec27162_3608_1_71 A) (ec27162_3608_1_6 A)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_3608_1_255 A B) (Nat.add ec27162_3608_1_142 ec27162_3608_1_197) Bool.false :=
  fun (A B : Real) ↦ ec27162_3608_1_304 A B (ec27162_3608_1_352 A B)

omit g in
@[reducible] noncomputable def ec27162_4222_1_96 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_4222_1_78

omit g in
@[reducible] noncomputable def ec27162_4222_1_116 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_4222_1_78

omit g in
@[reducible] noncomputable def ec27162_4222_1_128 :
    Nat :=
  ec27162_4222_1_96 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_4222_1_133 :
    Nat :=
  ec27162_4222_1_116 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_4222_1_169 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_4222_1_121

omit g in
@[reducible] noncomputable def ec27162_4222_1_181 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_4222_1_121

omit g in
@[reducible] noncomputable def ec27162_4222_1_182 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_4222_1_122

omit g in
@[reducible] noncomputable def ec27162_4222_1_185 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_4222_1_122

omit g in
@[reducible] noncomputable def ec27162_4222_1_195 :
    Nat :=
  Nat.add (nat_lit 0) ec27162_4222_1_133

omit g in
@[reducible] noncomputable def ec27162_4222_1_202 :
    Nat :=
  Nat.mul (nat_lit 302231454903657293414400) ec27162_4222_1_128

omit g in
@[reducible] noncomputable def ec27162_4222_1_206 :
    Nat :=
  ec27162_4222_1_185 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_4222_1_210 :
    Nat :=
  ec27162_4222_1_182 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_4222_1_232 :
    Nat :=
  ec27162_4222_1_169 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_4222_1_252 :
    Nat :=
  ec27162_4222_1_181 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_4222_1_256 :
    Nat :=
  ec27162_4222_1_116 ec27162_4222_1_47

omit g in
@[reducible] noncomputable def ec27162_4222_1_267 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec27162_4222_1_206

omit g in
@[reducible] noncomputable def ec27162_4222_1_277 :
    Nat :=
  ec27162_4222_1_182 ec27162_4222_1_2

omit g in
@[reducible] noncomputable def ec27162_4222_1_278 :
    Nat :=
  ec27162_4222_1_185 ec27162_4222_1_2

omit g in
@[reducible] noncomputable def ec27162_4222_1_292 :
    Nat :=
  ec27162_4222_1_169 ec27162_4222_1_3

omit g in
@[reducible] noncomputable def ec27162_4222_1_312 :
    Nat :=
  Nat.mul (nat_lit 18446744073709551616) ec27162_4222_1_210

omit g in
@[reducible] noncomputable def ec27162_4222_1_328 :
    Nat :=
  Nat.mul (nat_lit 1208925819614629173657600) ec27162_4222_1_252

omit g in
@[reducible] noncomputable def ec27162_4222_1_343 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 302231454903657293414398)) ec27162_4222_1_195

omit g in
@[reducible] noncomputable def ec27162_4222_1_351 :
    Nat :=
  ec27162_4222_1_181 ec27162_4222_1_70

omit g in
@[reducible] noncomputable def ec27162_4222_1_352 :
    Nat :=
  ec27162_4222_1_169 ec27162_4222_1_70

omit g in
@[reducible] noncomputable def ec27162_4222_1_355 :
    Nat :=
  Nat.mul (nat_lit 4) ec27162_4222_1_292

omit g in
@[reducible] noncomputable def ec27162_4222_1_368 :
    Nat :=
  Nat.mul (nat_lit 65536) ec27162_4222_1_277

omit g in
@[reducible] noncomputable def ec27162_4222_1_371 :
    Nat :=
  ec27162_4222_1_185 ec27162_4222_1_75

omit g in
@[reducible] noncomputable def ec27162_4222_1_441 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_4222_1_434

omit g in
@[reducible] noncomputable def ec27162_4222_1_445 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_4222_1_434

omit g in
@[reducible] noncomputable def ec27162_4222_1_447 :
    Nat :=
  ec27162_4222_1_441 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_4222_1_452 :
    Nat :=
  ec27162_4222_1_445 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_4222_1_455 :
    Nat :=
  Nat.add ec27162_4222_1_202 ec27162_4222_1_256

omit g in
@[reducible] noncomputable def ec27162_4222_1_483 :
    Nat :=
  ec27162_4222_1_441 ec27162_4222_1_33

omit g in
@[reducible] noncomputable def ec27162_4222_1_485 :
    Nat :=
  ec27162_4222_1_445 ec27162_4222_1_33

omit g in
@[reducible] noncomputable def ec27162_4222_1_492 :
    Nat :=
  ec27162_4222_1_445 ec27162_4222_1_67

omit g in
@[reducible] noncomputable def ec27162_4222_1_494 :
    Nat :=
  ec27162_4222_1_441 ec27162_4222_1_67

omit g in
@[reducible] noncomputable def ec27162_4222_1_501 :
    Nat :=
  Nat.add (nat_lit 0) ec27162_4222_1_485

omit g in
@[reducible] noncomputable def ec27162_4222_1_502 :
    Nat :=
  Nat.add ec27162_4222_1_312 ec27162_4222_1_278

omit g in
@[reducible] noncomputable def ec27162_4222_1_503 :
    Nat :=
  Nat.mul (nat_lit 18446744073709551616) ec27162_4222_1_483

omit g in
@[reducible] noncomputable def ec27162_4222_1_507 :
    Nat :=
  Nat.mul (nat_lit 70) ec27162_4222_1_485

omit g in
@[reducible] noncomputable def ec27162_4222_1_508 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec27162_4222_1_475

omit g in
@[reducible] noncomputable def ec27162_4222_1_517 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_4222_1_498

omit g in
@[reducible] noncomputable def ec27162_4222_1_518 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_4222_1_498

omit g in
@[reducible] noncomputable def ec27162_4222_1_519 :
    Nat :=
  ec27162_4222_1_517 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_4222_1_520 :
    Nat :=
  Nat.add ec27162_4222_1_328 ec27162_4222_1_352

omit g in
@[reducible] noncomputable def ec27162_4222_1_524 :
    Nat :=
  Nat.add ec27162_4222_1_371 ec27162_4222_1_267

omit g in
@[reducible] noncomputable def ec27162_4222_1_525 :
    Nat :=
  ec27162_4222_1_441 ec27162_4222_1_146

omit g in
@[reducible] noncomputable def ec27162_4222_1_529 :
    Nat :=
  ec27162_4222_1_445 ec27162_4222_1_146

omit g in
@[reducible] noncomputable def ec27162_4222_1_532 :
    Nat :=
  ec27162_4222_1_518 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_4222_1_541 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_4222_1_522

omit g in
@[reducible] noncomputable def ec27162_4222_1_542 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_4222_1_522

omit g in
@[reducible] noncomputable def ec27162_4222_1_543 :
    Nat :=
  ec27162_4222_1_25 ec27162_4222_1_502

omit g in
@[reducible] noncomputable def ec27162_4222_1_544 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 461168601842738790329)) ec27162_4222_1_501

omit g in
@[reducible] noncomputable def ec27162_4222_1_545 :
    Nat :=
  Nat.add ec27162_4222_1_351 ec27162_4222_1_355

omit g in
@[reducible] noncomputable def ec27162_4222_1_546 :
    Nat :=
  ec27162_4222_1_517 ec27162_4222_1_22

omit g in
@[reducible] noncomputable def ec27162_4222_1_547 :
    Nat :=
  ec27162_4222_1_542 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_4222_1_550 :
    Nat :=
  ec27162_4222_1_441 ec27162_4222_1_253

omit g in
@[reducible] noncomputable def ec27162_4222_1_554 :
    Nat :=
  ec27162_4222_1_541 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_4222_1_558 :
    Nat :=
  ec27162_4222_1_518 ec27162_4222_1_22

omit g in
@[reducible] noncomputable def ec27162_4222_1_559 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec27162_4222_1_532

omit g in
@[reducible] noncomputable def ec27162_4222_1_565 :
    Nat :=
  ec27162_4222_1_445 ec27162_4222_1_253

omit g in
@[reducible] noncomputable def ec27162_4222_1_566 :
    Nat :=
  Nat.mul (nat_lit 18446744073709551616) ec27162_4222_1_519

omit g in
@[reducible] noncomputable def ec27162_4222_1_567 :
    Nat :=
  Nat.add (nat_lit 0) ec27162_4222_1_532

omit g in
@[reducible] noncomputable def ec27162_4222_1_573 :
    Nat :=
  ec27162_4222_1_541 ec27162_4222_1_13

omit g in
@[reducible] noncomputable def ec27162_4222_1_574 :
    Nat :=
  ec27162_4222_1_542 ec27162_4222_1_13

omit g in
@[reducible] noncomputable def ec27162_4222_1_575 :
    Nat :=
  ec27162_4222_1_517 ec27162_4222_1_76

omit g in
@[reducible] noncomputable def ec27162_4222_1_579 :
    Nat :=
  ec27162_4222_1_441 ec27162_4222_1_330

omit g in
@[reducible] noncomputable def ec27162_4222_1_580 :
    Nat :=
  ec27162_4222_1_518 ec27162_4222_1_76

omit g in
@[reducible] noncomputable def ec27162_4222_1_582 :
    Nat :=
  Nat.mul (nat_lit 70) ec27162_4222_1_547

omit g in
@[reducible] noncomputable def ec27162_4222_1_585 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec27162_4222_1_547

omit g in
@[reducible] noncomputable def ec27162_4222_1_586 :
    Nat :=
  Nat.mul (nat_lit 10000000000) ec27162_4222_1_554

omit g in
@[reducible] noncomputable def ec27162_4222_1_592 :
    Nat :=
  Nat.add (nat_lit 0) ec27162_4222_1_547

omit g in
@[reducible] noncomputable def ec27162_4222_1_594 :
    Nat :=
  ec27162_4222_1_445 ec27162_4222_1_330

omit g in
@[reducible] noncomputable def ec27162_4222_1_597 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 39614081238685424688701636607)) ec27162_4222_1_567

omit g in
@[reducible] noncomputable def ec27162_4222_1_602 :
    Nat :=
  Nat.mul (nat_lit 100) ec27162_4222_1_579

omit g in
@[reducible] noncomputable def ec27162_4222_1_607 :
    Nat :=
  ec27162_4222_1_445 ec27162_4222_1_369

omit g in
@[reducible] noncomputable def ec27162_4222_1_609 :
    Nat :=
  ec27162_4222_1_517 ec27162_4222_1_147

omit g in
@[reducible] noncomputable def ec27162_4222_1_611 :
    Nat :=
  ec27162_4222_1_542 ec27162_4222_1_83

omit g in
@[reducible] noncomputable def ec27162_4222_1_616 :
    Nat :=
  Nat.mul (nat_lit 100) ec27162_4222_1_573

omit g in
@[reducible] noncomputable def ec27162_4222_1_617 :
    Nat :=
  ec27162_4222_1_541 ec27162_4222_1_83

omit g in
@[reducible] noncomputable def ec27162_4222_1_618 :
    Nat :=
  Nat.mul (nat_lit 1) ec27162_4222_1_574

omit g in
@[reducible] noncomputable def ec27162_4222_1_621 :
    Nat :=
  ec27162_4222_1_441 ec27162_4222_1_369

omit g in
@[reducible] noncomputable def ec27162_4222_1_623 :
    Nat :=
  Nat.mul (nat_lit 2) ec27162_4222_1_594

omit g in
@[reducible] noncomputable def ec27162_4222_1_625 :
    Nat :=
  ec27162_4222_1_518 ec27162_4222_1_147

omit g in
@[reducible] noncomputable def ec27162_4222_1_629 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 1073725436238838021094)) ec27162_4222_1_592

omit g in
@[reducible] noncomputable def ec27162_4222_1_634 :
    Nat :=
  ec27162_4222_1_517 ec27162_4222_1_240

omit g in
@[reducible] noncomputable def ec27162_4222_1_635 :
    Nat :=
  Nat.mul (nat_lit 65536) ec27162_4222_1_617

omit g in
@[reducible] noncomputable def ec27162_4222_1_639 :
    Nat :=
  ec27162_4222_1_441 ec27162_4222_1_396

omit g in
@[reducible] noncomputable def ec27162_4222_1_642 :
    Nat :=
  ec27162_4222_1_541 ec27162_4222_1_152

omit g in
@[reducible] noncomputable def ec27162_4222_1_644 :
    Nat :=
  ec27162_4222_1_542 ec27162_4222_1_152

omit g in
@[reducible] noncomputable def ec27162_4222_1_645 :
    Nat :=
  ec27162_4222_1_518 ec27162_4222_1_240

omit g in
@[reducible] noncomputable def ec27162_4222_1_649 :
    Nat :=
  ec27162_4222_1_445 ec27162_4222_1_396

omit g in
@[reducible] noncomputable def ec27162_4222_1_656 :
    Nat :=
  Nat.mul (nat_lit 65536) ec27162_4222_1_634

omit g in
@[reducible] noncomputable def ec27162_4222_1_657 :
    Nat :=
  ec27162_4222_1_541 ec27162_4222_1_238

omit g in
@[reducible] noncomputable def ec27162_4222_1_660 :
    Nat :=
  ec27162_4222_1_518 ec27162_4222_1_290

omit g in
@[reducible] noncomputable def ec27162_4222_1_661 :
    Nat :=
  ec27162_4222_1_542 ec27162_4222_1_238

omit g in
@[reducible] noncomputable def ec27162_4222_1_663 :
    Nat :=
  ec27162_4222_1_517 ec27162_4222_1_290

omit g in
@[reducible] noncomputable def ec27162_4222_1_679 :
    Nat :=
  ec27162_4222_1_542 ec27162_4222_1_320

omit g in
@[reducible] noncomputable def ec27162_4222_1_682 :
    Nat :=
  ec27162_4222_1_518 ec27162_4222_1_370

omit g in
@[reducible] noncomputable def ec27162_4222_1_687 :
    Nat :=
  ec27162_4222_1_517 ec27162_4222_1_370

omit g in
@[reducible] noncomputable def ec27162_4222_1_691 :
    Nat :=
  ec27162_4222_1_541 ec27162_4222_1_320

omit g in
@[reducible] noncomputable def ec27162_4222_1_713 :
    Nat :=
  ec27162_4222_1_517 ec27162_4222_1_399

omit g in
@[reducible] noncomputable def ec27162_4222_1_718 :
    Nat :=
  Nat.mul (nat_lit 65536) ec27162_4222_1_691

omit g in
@[reducible] noncomputable def ec27162_4222_1_719 :
    Nat :=
  Nat.add ec27162_4222_1_368 ec27162_4222_1_524

omit g in
@[reducible] noncomputable def ec27162_4222_1_724 :
    Nat :=
  ec27162_4222_1_518 ec27162_4222_1_399

omit g in
@[reducible] noncomputable def ec27162_4222_1_726 :
    Nat :=
  ec27162_4222_1_542 ec27162_4222_1_365

omit g in
@[reducible] noncomputable def ec27162_4222_1_729 :
    Nat :=
  ec27162_4222_1_541 ec27162_4222_1_365

omit g in
@[reducible] noncomputable def ec27162_4222_1_749 :
    Nat :=
  ec27162_4222_1_517 ec27162_4222_1_437

omit g in
@[reducible] noncomputable def ec27162_4222_1_750 :
    Nat :=
  ec27162_4222_1_541 ec27162_4222_1_394

omit g in
@[reducible] noncomputable def ec27162_4222_1_753 :
    Nat :=
  ec27162_4222_1_518 ec27162_4222_1_437

omit g in
@[reducible] noncomputable def ec27162_4222_1_764 :
    Nat :=
  ec27162_4222_1_542 ec27162_4222_1_394

omit g in
theorem ec27162_4222_1_767 :
    ∀ (A : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4835703278458516699086852) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4835703278458516699086852) ec27162_4222_1_122 (ec27162_4222_1_637 A) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278458516699086852) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4835703278458516699086852) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4835703278458516699086852) ec27162_4222_1_122 (ec27162_4222_1_637 A)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_4222_1_122 d) :=
  fun (A : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 4835703278458516699086852) ec27162_4222_1_122 (ec27162_4222_1_637 A)

omit g in
theorem ec27162_4222_1_768 :
    ∀ (A : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4835703278458516699086852) ec27162_4222_1_122 (ec27162_4222_1_637 A) ec27162_4222_1_122 (ec27162_4222_1_637 A) :=
  fun (A : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 4835703278458516699086852) ec27162_4222_1_122 (ec27162_4222_1_637 A)

omit g in
theorem ec27162_4222_1_771 :
    ∀ (A : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4835703278458516699086852) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4835703278458516699086852) ec27162_4222_1_122 (ec27162_4222_1_637 A) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278458516699086852) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4835703278458516699086852) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4835703278458516699086852) ec27162_4222_1_122 (ec27162_4222_1_637 A) d t :=
  fun (A : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 4835703278458516699086852) ec27162_4222_1_122 (ec27162_4222_1_637 A)

omit g in
theorem ec27162_4222_1_772 :
    ∀ (A : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4835703278458516699086852) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4835703278458516699086852) ec27162_4222_1_122 (ec27162_4222_1_637 A) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278458516699086852) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4835703278458516699086852) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4835703278458516699086852) ec27162_4222_1_122 (ec27162_4222_1_637 A)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_4222_1_122 d) :=
  fun (A : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 4835703278458516699086852) ec27162_4222_1_122 (ec27162_4222_1_637 A)

omit g in
@[reducible] noncomputable def ec27162_4222_1_778 :
    Nat :=
  ec27162_4222_1_542 ec27162_4222_1_421

omit g in
@[reducible] noncomputable def ec27162_4222_1_781 :
    Nat :=
  Nat.mul (nat_lit 65536) ec27162_4222_1_749

omit g in
theorem ec27162_4222_1_782 :
    ∀ (A x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_4222_1_769 A) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_4222_1_769 A) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (A : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec27162_4222_1_769 A)

omit g in
@[reducible] noncomputable def ec27162_4222_1_783 :
    Nat :=
  Nat.mul (nat_lit 65536) ec27162_4222_1_750

omit g in
@[reducible] noncomputable def ec27162_4222_1_786 :
    Nat :=
  ec27162_4222_1_541 ec27162_4222_1_421

omit g in
theorem ec27162_4222_1_788 :
    ∀ (A x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_4222_1_769 A) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_4222_1_769 A) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_769 A) (Nat.add k l) Bool.true :=
  fun (A : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec27162_4222_1_769 A)

omit g in
@[reducible] noncomputable def ec27162_4222_1_789 :
    Nat :=
  ec27162_4222_1_517 ec27162_4222_1_463

omit g in
@[reducible] noncomputable def ec27162_4222_1_790 :
    Nat :=
  ec27162_4222_1_518 ec27162_4222_1_463

omit g in
@[reducible] noncomputable def ec27162_4222_1_806 :
    Nat :=
  ec27162_4222_1_541 ec27162_4222_1_457

omit g in
@[reducible] noncomputable def ec27162_4222_1_811 :
    Nat :=
  ec27162_4222_1_517 ec27162_4222_1_479

omit g in
@[reducible] noncomputable def ec27162_4222_1_812 :
    Nat :=
  ec27162_4222_1_518 ec27162_4222_1_479

omit g in
@[reducible] noncomputable def ec27162_4222_1_815 :
    Nat :=
  ec27162_4222_1_542 ec27162_4222_1_457

omit g in
@[reducible] noncomputable def ec27162_4222_1_829 :
    Nat :=
  ec27162_4222_1_542 ec27162_4222_1_478

omit g in
@[reducible] noncomputable def ec27162_4222_1_832 :
    Nat :=
  ec27162_4222_1_541 ec27162_4222_1_478

omit g in
@[reducible] noncomputable def ec27162_4222_1_840 :
    Nat :=
  ec27162_4222_1_541 ec27162_4222_1_504

omit g in
@[reducible] noncomputable def ec27162_4222_1_841 :
    Nat :=
  Nat.add ec27162_4222_1_494 ec27162_4222_1_529

omit g in
@[reducible] noncomputable def ec27162_4222_1_860 :
    Nat :=
  ec27162_4222_1_542 ec27162_4222_1_504

omit g in
theorem ec27162_4222_1_865 :
    ∀ (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_4222_1_851 A) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (A : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec27162_4222_1_851 A)

omit g in
@[reducible] noncomputable def ec27162_4222_1_869 :
    Nat :=
  Nat.add ec27162_4222_1_550 ec27162_4222_1_492

omit g in
@[reducible] noncomputable def ec27162_4222_1_873 :
    Nat :=
  Nat.add ec27162_4222_1_503 ec27162_4222_1_565

omit g in
@[reducible] noncomputable def ec27162_4222_1_877 :
    Nat :=
  ec27162_4222_1_41 ec27162_4222_1_841

omit g in
@[reducible] noncomputable def ec27162_4222_1_885 :
    Nat :=
  Nat.add ec27162_4222_1_639 ec27162_4222_1_452

omit g in
@[reducible] noncomputable def ec27162_4222_1_893 :
    Nat :=
  ec27162_4222_1_45 ec27162_4222_1_873

omit g in
@[reducible] noncomputable def ec27162_4222_1_895 :
    Nat :=
  ec27162_4222_1_41 ec27162_4222_1_869

omit g in
@[reducible] noncomputable def ec27162_4222_1_908 :
    Nat :=
  Nat.add ec27162_4222_1_602 ec27162_4222_1_507

omit g in
@[reducible] noncomputable def ec27162_4222_1_912 :
    Nat :=
  ec27162_4222_1_41 ec27162_4222_1_885

omit g in
@[reducible] noncomputable def ec27162_4222_1_917 :
    Nat :=
  Nat.add ec27162_4222_1_546 ec27162_4222_1_580

omit g in
theorem ec27162_4222_1_938 :
    ∀ (A : Real) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_4222_1_769 A) ec27162_4222_1_102 ec27162_4222_1_206 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_4222_1_769 A) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec27162_4222_1_102) (Nat.mul n ec27162_4222_1_206) :=
  fun (A : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec27162_4222_1_769 A) ec27162_4222_1_102 ec27162_4222_1_206

omit g in
@[reducible] noncomputable def ec27162_4222_1_945 :
    Nat :=
  Nat.add ec27162_4222_1_625 ec27162_4222_1_559

omit g in
@[reducible] noncomputable def ec27162_4222_1_946 :
    Nat :=
  Nat.add ec27162_4222_1_566 ec27162_4222_1_625

omit g in
@[reducible] noncomputable def ec27162_4222_1_952 :
    Nat :=
  Nat.add ec27162_4222_1_609 ec27162_4222_1_558

omit g in
@[reducible] noncomputable def ec27162_4222_1_955 :
    Nat :=
  ec27162_4222_1_27 ec27162_4222_1_917

omit g in
@[reducible] noncomputable def ec27162_4222_1_962 :
    Nat :=
  Nat.add ec27162_4222_1_611 ec27162_4222_1_585

omit g in
@[reducible] noncomputable def ec27162_4222_1_964 :
    Nat :=
  Nat.add ec27162_4222_1_616 ec27162_4222_1_582

omit g in
@[reducible] noncomputable def ec27162_4222_1_968 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 2147483646)) ec27162_4222_1_946

omit g in
@[reducible] noncomputable def ec27162_4222_1_970 :
    Nat :=
  ec27162_4222_1_27 ec27162_4222_1_952

omit g in
@[reducible] noncomputable def ec27162_4222_1_977 :
    Nat :=
  Nat.add ec27162_4222_1_575 ec27162_4222_1_645

omit g in
@[reducible] noncomputable def ec27162_4222_1_978 :
    Nat :=
  Nat.add ec27162_4222_1_607 ec27162_4222_1_623

omit g in
@[reducible] noncomputable def ec27162_4222_1_981 :
    Nat :=
  ec27162_4222_1_1 ec27162_4222_1_964

omit g in
@[reducible] noncomputable def ec27162_4222_1_984 :
    Nat :=
  Nat.add ec27162_4222_1_644 ec27162_4222_1_618

omit g in
@[reducible] noncomputable def ec27162_4222_1_988 :
    Nat :=
  Nat.add ec27162_4222_1_621 ec27162_4222_1_649

omit g in
@[reducible] noncomputable def ec27162_4222_1_998 :
    Nat :=
  ec27162_4222_1_27 ec27162_4222_1_977

omit g in
@[reducible] noncomputable def ec27162_4222_1_1006 :
    Nat :=
  ec27162_4222_1_41 ec27162_4222_1_988

omit g in
@[reducible] noncomputable def ec27162_4222_1_1013 :
    Nat :=
  Nat.add ec27162_4222_1_726 ec27162_4222_1_585

omit g in
@[reducible] noncomputable def ec27162_4222_1_1031 :
    Nat :=
  Nat.add ec27162_4222_1_812 ec27162_4222_1_559

omit g in
@[reducible] noncomputable def ec27162_4222_1_1032 :
    Nat :=
  Nat.add ec27162_4222_1_682 ec27162_4222_1_660

omit g in
@[reducible] noncomputable def ec27162_4222_1_1051 :
    Nat :=
  Nat.add ec27162_4222_1_586 ec27162_4222_1_815

omit g in
@[reducible] noncomputable def ec27162_4222_1_1053 :
    Nat :=
  Nat.add ec27162_4222_1_729 ec27162_4222_1_661

omit g in
@[reducible] noncomputable def ec27162_4222_1_1055 :
    Nat :=
  Nat.add ec27162_4222_1_829 ec27162_4222_1_547

omit g in
@[reducible] noncomputable def ec27162_4222_1_1058 :
    Nat :=
  Nat.add ec27162_4222_1_687 ec27162_4222_1_724

omit g in
@[reducible] noncomputable def ec27162_4222_1_1065 :
    Nat :=
  ec27162_4222_1_40 ec27162_4222_1_1053

omit g in
@[reducible] noncomputable def ec27162_4222_1_1075 :
    Nat :=
  ec27162_4222_1_38 ec27162_4222_1_1051

omit g in
@[reducible] noncomputable def ec27162_4222_1_1078 :
    Nat :=
  Nat.add ec27162_4222_1_860 ec27162_4222_1_585

omit g in
@[reducible] noncomputable def ec27162_4222_1_1081 :
    Nat :=
  Nat.add ec27162_4222_1_679 ec27162_4222_1_764

omit g in
@[reducible] noncomputable def ec27162_4222_1_1084 :
    Nat :=
  ec27162_4222_1_25 ec27162_4222_1_1058

omit g in
@[reducible] noncomputable def ec27162_4222_1_1087 :
    Nat :=
  Nat.add ec27162_4222_1_806 ec27162_4222_1_661

omit g in
@[reducible] noncomputable def ec27162_4222_1_1088 :
    Nat :=
  Nat.add ec27162_4222_1_908 ec27162_4222_1_544

omit g in
@[reducible] noncomputable def ec27162_4222_1_1092 :
    Nat :=
  Nat.add ec27162_4222_1_657 ec27162_4222_1_829

omit g in
@[reducible] noncomputable def ec27162_4222_1_1093 :
    Nat :=
  Nat.add ec27162_4222_1_713 ec27162_4222_1_790

omit g in
@[reducible] noncomputable def ec27162_4222_1_1099 :
    Nat :=
  ec27162_4222_1_38 ec27162_4222_1_1087

omit g in
@[reducible] noncomputable def ec27162_4222_1_1100 :
    Nat :=
  Nat.add ec27162_4222_1_789 ec27162_4222_1_753

omit g in
@[reducible] noncomputable def ec27162_4222_1_1103 :
    Nat :=
  ec27162_4222_1_10 ec27162_4222_1_1092

omit g in
@[reducible] noncomputable def ec27162_4222_1_1106 :
    Nat :=
  ec27162_4222_1_25 ec27162_4222_1_1093

omit g in
@[reducible] noncomputable def ec27162_4222_1_1108 :
    Nat :=
  ec27162_4222_1_25 ec27162_4222_1_1100

omit g in
@[reducible] noncomputable def ec27162_4222_1_1113 :
    Nat :=
  Nat.add ec27162_4222_1_525 ec27162_4222_1_978

omit g in
@[reducible] noncomputable def ec27162_4222_1_1114 :
    Nat :=
  Nat.add ec27162_4222_1_832 ec27162_4222_1_778

omit g in
@[reducible] noncomputable def ec27162_4222_1_1119 :
    Nat :=
  ec27162_4222_1_41 ec27162_4222_1_1113

omit g in
@[reducible] noncomputable def ec27162_4222_1_1122 :
    Nat :=
  ec27162_4222_1_49 ec27162_4222_1_1114

omit g in
@[reducible] noncomputable def ec27162_4222_1_1129 :
    Nat :=
  Nat.add ec27162_4222_1_629 ec27162_4222_1_981

omit g in
@[reducible] noncomputable def ec27162_4222_1_1145 :
    Nat :=
  Nat.add ec27162_4222_1_781 ec27162_4222_1_945

omit g in
@[reducible] noncomputable def ec27162_4222_1_1154 :
    Nat :=
  Nat.add ec27162_4222_1_783 ec27162_4222_1_962

omit g in
@[reducible] noncomputable def ec27162_4222_1_1157 :
    Nat :=
  Nat.add ec27162_4222_1_877 ec27162_4222_1_893

omit g in
@[reducible] noncomputable def ec27162_4222_1_1163 :
    Nat :=
  ec27162_4222_1_40 ec27162_4222_1_1154

omit g in
@[reducible] noncomputable def ec27162_4222_1_1165 :
    Nat :=
  Nat.add ec27162_4222_1_656 ec27162_4222_1_1031

omit g in
@[reducible] noncomputable def ec27162_4222_1_1167 :
    Nat :=
  Nat.add ec27162_4222_1_718 ec27162_4222_1_1013

omit g in
@[reducible] noncomputable def ec27162_4222_1_1168 :
    Nat :=
  Nat.add ec27162_4222_1_786 ec27162_4222_1_984

omit g in
@[reducible] noncomputable def ec27162_4222_1_1174 :
    Nat :=
  Nat.add ec27162_4222_1_597 ec27162_4222_1_1084

omit g in
@[reducible] noncomputable def ec27162_4222_1_1176 :
    Nat :=
  Nat.add ec27162_4222_1_912 ec27162_4222_1_895

omit g in
@[reducible] noncomputable def ec27162_4222_1_1179 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 32767)) ec27162_4222_1_1165

omit g in
@[reducible] noncomputable def ec27162_4222_1_1180 :
    Nat :=
  ec27162_4222_1_40 ec27162_4222_1_1167

omit g in
@[reducible] noncomputable def ec27162_4222_1_1182 :
    Nat :=
  ec27162_4222_1_49 ec27162_4222_1_1168

omit g in
@[reducible] noncomputable def ec27162_4222_1_1186 :
    Nat :=
  Nat.add ec27162_4222_1_642 ec27162_4222_1_1081

omit g in
@[reducible] noncomputable def ec27162_4222_1_1188 :
    Nat :=
  Nat.add ec27162_4222_1_635 ec27162_4222_1_1078

omit g in
theorem ec27162_4222_1_1195 :
    ∀ (A : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4835703278458516699086852) ec27162_4222_1_122 (ec27162_4222_1_637 A) ec27162_4222_1_75 (ec27162_4222_1_489 A) :=
  fun (A : Real) ↦ ec27162_4222_1_771 A ec27162_4222_1_75 (ec27162_4222_1_56 A) (ec27162_4222_1_489 A) (ec27162_4222_1_768 A)

omit g in
@[reducible] noncomputable def ec27162_4222_1_1201 :
    Nat :=
  ec27162_4222_1_49 ec27162_4222_1_1186

omit g in
@[reducible] noncomputable def ec27162_4222_1_1202 :
    Nat :=
  ec27162_4222_1_45 ec27162_4222_1_1188

omit g in
@[reducible] noncomputable def ec27162_4222_1_1205 :
    Nat :=
  Nat.add ec27162_4222_1_811 ec27162_4222_1_1032

omit g in
@[reducible] noncomputable def ec27162_4222_1_1212 :
    Nat :=
  ec27162_4222_1_25 ec27162_4222_1_1205

omit g in
@[reducible] noncomputable def ec27162_4222_1_1220 :
    Nat :=
  Nat.add ec27162_4222_1_840 ec27162_4222_1_1055

omit g in
@[reducible] noncomputable def ec27162_4222_1_1228 :
    Nat :=
  ec27162_4222_1_45 ec27162_4222_1_1220

omit g in
@[reducible] noncomputable def ec27162_4222_1_1230 :
    Nat :=
  Nat.add ec27162_4222_1_998 ec27162_4222_1_968

omit g in
@[reducible] noncomputable def ec27162_4222_1_1262 :
    Nat :=
  Nat.add ec27162_4222_1_1006 ec27162_4222_1_1119

omit g in
@[reducible] noncomputable def ec27162_4222_1_1266 :
    Nat :=
  Nat.add ec27162_4222_1_955 ec27162_4222_1_1145

omit g in
@[reducible] noncomputable def ec27162_4222_1_1267 :
    Nat :=
  Nat.add ec27162_4222_1_1103 ec27162_4222_1_1075

omit g in
@[reducible] noncomputable def ec27162_4222_1_1285 :
    Nat :=
  Nat.add ec27162_4222_1_1065 ec27162_4222_1_1129

omit g in
theorem ec27162_4222_1_1286 :
    ∀ (A : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4835703278458516699086852) ec27162_4222_1_122 (ec27162_4222_1_637 A) ec27162_4222_1_2 ec27162_4222_1_298 :=
  fun (A : Real) ↦ ec27162_4222_1_771 A ec27162_4222_1_2 (ec27162_4222_1_111 A) ec27162_4222_1_298 (ec27162_4222_1_1195 A)

omit g in
@[reducible] noncomputable def ec27162_4222_1_1295 :
    Nat :=
  Nat.add ec27162_4222_1_970 ec27162_4222_1_1212

omit g in
@[reducible] noncomputable def ec27162_4222_1_1308 :
    Nat :=
  Nat.add ec27162_4222_1_1088 ec27162_4222_1_1176

omit g in
@[reducible] noncomputable def ec27162_4222_1_1319 :
    Nat :=
  Nat.add ec27162_4222_1_1122 ec27162_4222_1_1180

omit g in
@[reducible] noncomputable def ec27162_4222_1_1327 :
    Nat :=
  Nat.add ec27162_4222_1_1202 ec27162_4222_1_1163

omit g in
@[reducible] noncomputable def ec27162_4222_1_1335 :
    Nat :=
  Nat.add ec27162_4222_1_1201 ec27162_4222_1_1182

omit g in
@[reducible] noncomputable def ec27162_4222_1_1343 :
    Nat :=
  Nat.add ec27162_4222_1_1179 ec27162_4222_1_1230

omit g in
@[reducible] noncomputable def ec27162_4222_1_1348 :
    Nat :=
  Nat.add ec27162_4222_1_1099 ec27162_4222_1_1267

omit g in
@[reducible] noncomputable def ec27162_4222_1_1353 :
    Nat :=
  Nat.add ec27162_4222_1_1108 ec27162_4222_1_1266

omit g in
@[reducible] noncomputable def ec27162_4222_1_1365 :
    Nat :=
  Nat.add ec27162_4222_1_1157 ec27162_4222_1_1262

omit g in
@[reducible] noncomputable def ec27162_4222_1_1367 :
    Nat :=
  Nat.add ec27162_4222_1_1106 ec27162_4222_1_1295

omit g in
@[reducible] noncomputable def ec27162_4222_1_1400 :
    Nat :=
  Nat.add ec27162_4222_1_1228 ec27162_4222_1_1319

omit g in
@[reducible] noncomputable def ec27162_4222_1_1416 :
    Nat :=
  Nat.add ec27162_4222_1_1174 ec27162_4222_1_1367

omit g in
@[reducible] noncomputable def ec27162_4222_1_1445 :
    Nat :=
  Nat.add ec27162_4222_1_1285 ec27162_4222_1_1348

omit g in
@[reducible] noncomputable def ec27162_4222_1_1451 :
    Nat :=
  Nat.add ec27162_4222_1_1327 ec27162_4222_1_1335

omit g in
@[reducible] noncomputable def ec27162_4222_1_1456 :
    Nat :=
  Nat.add ec27162_4222_1_1353 ec27162_4222_1_1343

omit g in
@[reducible] noncomputable def ec27162_4222_1_1497 :
    Nat :=
  Nat.add ec27162_4222_1_1400 ec27162_4222_1_1451

end Setup

/-! ## Target -/

/-! ## Lift -/

end OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_HighPrecisionTransport
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.ABC.Decoder.instNonemptyAmbient _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldQ _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instIntCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg
attribute [-simp] _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Leakage and height after high precision correction

Lift the correction factor of `ShiftCongruences` entrywise to integers.
Except possibly in the last rows at a node, its support is local to
that node. Counting the exceptional rows bounds the leakage. Choosing
least residues bounds the logarithmic height of the matrix.
-/

namespace OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Precision

open ABC.Transport Hermite ABC.Decoder Transcendence.MatrixApprox Matrix Real

variable {m ν b : ℕ}

variable {G : Type} {D : ℝ}

/-- Leakage of a banded lift (at an arbitrary packet prime). -/
theorem leaks (hν : 0 < ν) {p : ℕ} [Fact p.Prime] {P : _root_.OAI.NumberTheory.ABC.Decoder.Packet G p}
    (dim : (Fintype.card P.V : ℝ) ≤ D * Fintype.card P.B)
    (y : Fin m → G) {B : Matrix (_root_.OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) (_root_.OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ℤ} (band : Banded b B) :
    Leaks P (fun j => y j.1) (fun j => y j.1) B (D * b / ν) := by
  refine (LowRank.of_rows (fun i => ν < i.1.2.val + b) ?_).mono ?_
  · rintro ⟨i,v⟩ ⟨j,w⟩ h
    rw [discrepancy_apply]
    simp only [Function.comp_apply]
    by_cases e : i.1 = j.1
    · rw [e, sub_self, mul_zero]
    · rw [red_apply, band i j (le_of_not_gt h) e, Int.cast_zero, zero_mul]
  · calc
      _ ≤ (m : ℝ) * b * Fintype.card P.V := by exact_mod_cast count m ν b P.V
      _ ≤ (m : ℝ) * b * (D * Fintype.card P.B) :=
        mul_le_mul_of_nonneg_left dim (by positivity)
      _ = _ := by
        simp only [_root_.OAI.NumberTheory.ABC.Transport.Hermite.Slot, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
        field_simp

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Precision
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

@[reducible] noncomputable def ec74239_1547_1_256 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec74239_1547_1_248

@[reducible] noncomputable def ec74239_1547_1_257 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64) ec74239_1547_1_248

@[reducible] noncomputable def ec74239_1547_1_258 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec74239_1547_1_248

@[reducible] noncomputable def ec74239_1547_1_260 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 14) ec74239_1547_1_248

@[reducible] noncomputable def ec74239_1547_1_302 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec74239_1547_1_100 ec74239_1547_1_257

variable {P} {ι : Type} [Fintype ι]

variable {R S : Matrix ι ι ℤ}
  {d e : ℝ}

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_268 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64) ec74239_5041_1_256

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_270 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec74239_5041_1_256

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_271 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec74239_5041_1_256

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_320 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec74239_5041_1_93 ec74239_5041_1_268

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_NetworkExistence
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Existence of simultaneous transports at the simulation primes

Ordinary box expansion gives a common transport from the initial box
to an intermediate box. From there, expand to the scale of the padding
list, realize the central translation, and return along the translated
expansion. At each helper the second transport agrees with the target
modulo a prime power. Both transports use integer matrices.
-/

noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport

open OAI.NumberTheory.ABC Decoder Transport Real Filter

attribute [local instance] s_ne_zero

/-! ## Three scales besides those internal to `CentralTransport` -/

variable (P : ProbeParameters)

variable {P}

/-! ## Assembling on common lists -/

/-! ## Invoking the construction at sufficiently large q -/

theorem ec53021_7088_1_373 :
    ∀ (y : Real), @LT.lt.{0} Real Real.instLT ec53021_7088_1_359 y → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) ec53021_7088_1_359 → @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true ec53021_7088_1_359) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true y) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.liftLt Bool.true ec53021_7088_1_359

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_ProbeScales
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Parameter choices

From glued data at height `H` with digit width `H/K`, we set up the scale of the
obstruction at a slightly larger height `height = 4 C H`.

We interpose `R = exp exp K` (controls dimension and log norms), and use a very large
power of two `Q` and channel count `n = Q²`. The resulting hierarchy is roughly

`C ≪ K ≪ R ≪ n ≤ size ≪ H`.

In particular there is room for all the simulation primes, with log sizes on a very
small but controlled scale relative to `height`.
-/

section
noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement

open Real (exp)

variable (g : JetAgreement)

def R : ℝ := exp (exp g.K)

def Q : ℕ := 2 ^ ⌈g.R⌉₊

lemma Q_pos : 0 < g.Q := by unfold Q; positivity

end OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement
end
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_SimulationPrimes
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0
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

theorem ec99356_1262_1_36 :
    ∀ (L : Real), @LT.lt.{0} Real Real.instLT (@Nat.cast.{0} Real Real.instNatCast (@Nat.ceil.{0} Real Real.semiring Real.partialOrder (@FloorRing.toFloorSemiring.{0} Real Real.instRing Real.linearOrder Real.instFloorRing) (Real.exp L))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (@Max.max.{0} Real Real.instMax (Real.exp L) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne))) :=
  fun (L : Real) ↦ (ec99356_1262_1_8 L).2.1

@[reducible] noncomputable def ec99356_1262_1_199 :
    Nat :=
  ec99356_1262_1_117 ec99356_1262_1_2

@[reducible] noncomputable def ec99356_1262_1_202 :
    Nat :=
  ec99356_1262_1_119 ec99356_1262_1_10

@[reducible] noncomputable def ec99356_1262_1_205 :
    Nat :=
  Nat.mul (nat_lit 20) ec99356_1262_1_152

@[reducible] noncomputable def ec99356_1262_1_213 :
    Nat :=
  ec99356_1262_1_104 ec99356_1262_1_13

@[reducible] noncomputable def ec99356_1262_1_223 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 262141)) ec99356_1262_1_135

@[reducible] noncomputable def ec99356_1262_1_225 :
    Nat :=
  ec99356_1262_1_114 ec99356_1262_1_60

@[reducible] noncomputable def ec99356_1262_1_228 :
    Nat :=
  ec99356_1262_1_126 ec99356_1262_1_63

@[reducible] noncomputable def ec99356_1262_1_232 :
    Nat :=
  ec99356_1262_1_107 ec99356_1262_1_66

@[reducible] noncomputable def ec99356_1262_1_241 :
    Nat :=
  ec99356_1262_1_117 ec99356_1262_1_47

@[reducible] noncomputable def ec99356_1262_1_250 :
    Nat :=
  ec99356_1262_1_119 ec99356_1262_1_60

@[reducible] noncomputable def ec99356_1262_1_251 :
    Nat :=
  ec99356_1262_1_118 ec99356_1262_1_53

@[reducible] noncomputable def ec99356_1262_1_253 :
    Nat :=
  ec99356_1262_1_111 ec99356_1262_1_63

@[reducible] noncomputable def ec99356_1262_1_261 :
    Nat :=
  Nat.mul (nat_lit 3) ec99356_1262_1_232

@[reducible] noncomputable def ec99356_1262_1_267 :
    Nat :=
  Nat.mul (nat_lit 65536) ec99356_1262_1_228

@[reducible] noncomputable def ec99356_1262_1_301 :
    Nat :=
  Nat.add ec99356_1262_1_225 ec99356_1262_1_157

@[reducible] noncomputable def ec99356_1262_1_304 :
    Nat :=
  Nat.add ec99356_1262_1_251 ec99356_1262_1_142

@[reducible] noncomputable def ec99356_1262_1_306 :
    Nat :=
  Nat.add ec99356_1262_1_155 ec99356_1262_1_225

@[reducible] noncomputable def ec99356_1262_1_314 :
    Nat :=
  Nat.add ec99356_1262_1_205 ec99356_1262_1_253

@[reducible] noncomputable def ec99356_1262_1_332 :
    Nat :=
  Nat.add ec99356_1262_1_213 ec99356_1262_1_261

@[reducible] noncomputable def ec99356_1262_1_338 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 65535)) ec99356_1262_1_314

@[reducible] noncomputable def ec99356_1262_1_383 :
    Nat :=
  Nat.add ec99356_1262_1_202 ec99356_1262_1_301

end OAI.NumberTheory.EffectiveVojta.Obstruction.Probe
end


