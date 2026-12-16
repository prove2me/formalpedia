-- Prove2me | Definitions.hex_9e.hex_db.Def_OAIQ844VE069
-- name    : OAIQ844VE069
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T17:12:27.803322+00:00
-- url     : https://prove2.me/theorems/9edb1dec-7663-513a-818b-a37b22f3af14
-- title:
--   Definitions bundle OAIQ844VE069 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 65 declarations of OpenAI's Lean: 31 definitions and 34 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_1428`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_177`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_646`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_78`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_81`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_87`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_3854`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_4047`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_4413`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_4441`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_4444`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_4797`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_5065`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_5461`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_5674`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_6036`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_6219`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_6474`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_6664`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_6795`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_7007`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_7234`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_7419`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_7427`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_7674`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_7711`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_7721`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_7731`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_7739`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_7740`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec69537_1574_1_30`.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Jacobian_GluingCorrection`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/GluingCorrection.lean), [`EffectiveVojta_Jacobian_ShortRows`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/ShortRows.lean), [`EffectiveVojta_Obstruction_Padding`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/Padding.lean), [`EffectiveVojta_Obstruction_TransportParameters`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/TransportParameters.lean), [`Transcendence_MatrixApprox_Basic`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/MatrixApprox/Basic.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE027`, `OAIQ844VE028`, `OAIQ844VE029`, `OAIQ844VE030`, `OAIQ844VE031`, `OAIQ844VE032`, `OAIQ844VE033`, `OAIQ844VE034`, `OAIQ844VE035`, `OAIQ844VE036`, `OAIQ844VE037` and `OAIQ844VE038` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE094`, `OAIQ844VE097` and `OAIQ844VE098`.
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
import Definitions.hex_a4.hex_37.Def_OAIQ844VE027
import Definitions.hex_0c.hex_9c.Def_OAIQ844VE028
import Definitions.hex_70.hex_1f.Def_OAIQ844VE029
import Definitions.hex_7e.hex_c1.Def_OAIQ844VE030
import Definitions.hex_17.hex_d9.Def_OAIQ844VE031
import Definitions.hex_ae.hex_ab.Def_OAIQ844VE032
import Definitions.hex_f9.hex_10.Def_OAIQ844VE033
import Definitions.hex_72.hex_a2.Def_OAIQ844VE034
import Definitions.hex_24.hex_21.Def_OAIQ844VE035
import Definitions.hex_3d.hex_1f.Def_OAIQ844VE036
import Definitions.hex_9a.hex_85.Def_OAIQ844VE037
import Definitions.hex_4c.hex_bc.Def_OAIQ844VE038

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_GluingCorrection
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat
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

omit g [Fact p.Prime] in
theorem ec73929_4902_1_425 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) ec73929_4902_1_339 ec73929_4902_1_76) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) Bool.false (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (nat_lit 10) ec73929_4902_1_76) (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (nat_lit 1) ec73929_4902_1_76) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.pow ec73929_4902_1_339 ec73929_4902_1_76 (nat_lit 10) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))

omit g [Fact p.Prime] in
theorem ec73929_4902_1_680 :
    @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (nat_lit 0) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) ec73929_4902_1_478) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 10000000000) ec73929_4902_1_107)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec73929_4902_1_478 ec73929_4902_1_107 Bool.false (nat_lit 10000000000) (nat_lit 0) ec73929_4902_1_425

/-! ## Single correction -/

/-! ## Correcting -/

end Augmented

end OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_ShortRows
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat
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

variable {A D κ H c B K : ℝ}

variable (g : Setup A D κ H c B K)

/-! ## Monomial estimates -/

include g

/-! ## Target -/

omit g in
theorem ec27162_7006_1_17 :
    ∀ (K : Real), And (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@Inv.inv.{0} Real Real.instInv K)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false K))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) K → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@Inv.inv.{0} Real Real.instInv K)) (And (@LT.lt.{0} Real Real.instLT K (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@Inv.inv.{0} Real Real.instInv K) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) K → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@Inv.inv.{0} Real Real.instInv K)) (@LE.le.{0} Real Real.instLE K (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@Inv.inv.{0} Real Real.instInv K) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)))))) :=
  fun (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.inv_rules Bool.false K

omit g in
theorem ec27162_7006_1_23 :
    ∀ (sy : Bool) (m n : Nat) (x y : Real), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell m (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn sy y)) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false m x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false n y) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLe Bool.false Bool.false

omit g in
theorem ec27162_7006_1_60 :
    ∀ (H : Real), And (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@Inv.inv.{0} Real Real.instInv H)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false H))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) H → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@Inv.inv.{0} Real Real.instInv H)) (And (@LT.lt.{0} Real Real.instLT H (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@Inv.inv.{0} Real Real.instInv H) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) H → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@Inv.inv.{0} Real Real.instInv H)) (@LE.le.{0} Real Real.instLE H (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@Inv.inv.{0} Real Real.instInv H) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)))))) :=
  fun (H : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.inv_rules Bool.false H

omit g in
theorem ec27162_7006_1_75 :
    ∀ (H : Real), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@Inv.inv.{0} Real Real.instInv H)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false H)) :=
  fun (H : Real) ↦ (ec27162_7006_1_60 H).1

omit g in
theorem ec27162_7006_1_76 :
    ∀ (K : Real), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@Inv.inv.{0} Real Real.instInv K)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false K)) :=
  fun (K : Real) ↦ (ec27162_7006_1_17 K).1

omit g in
@[reducible] noncomputable def ec27162_7006_1_78 :
    Real → Real :=
  fun (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec27162_7006_1_47 K)

omit g in
theorem ec27162_7006_1_80 :
    ∀ (K : Real), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) K → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@Inv.inv.{0} Real Real.instInv K) :=
  fun (K : Real) ↦ (ec27162_7006_1_17 K).2.1

omit g in
@[reducible] noncomputable def ec27162_7006_1_81 :
    Real → Real :=
  fun (H : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec27162_7006_1_56 H)

omit g in
theorem ec27162_7006_1_83 :
    ∀ (B K : Real), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) K → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) B → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) K B)) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) K → @LT.lt.{0} Real Real.instLT B (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) K B) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT K (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) B → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) K B) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT K (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT B (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) K B)) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) K → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) B → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) K B)) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) K → @LE.le.{0} Real Real.instLE B (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) K B) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE K (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) B → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) K B) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE K (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE B (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) K B)) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) K → @LE.le.{0} Real Real.instLE K (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) K B) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) B → @LE.le.{0} Real Real.instLE B (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) K B) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) K B) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) K B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true K) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true B))) (@LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) K B) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) K B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true K) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true B))))))))))))) :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.true K B

omit g in
@[reducible] noncomputable def ec27162_7006_1_87 :
    Real → Real → Real :=
  fun (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec27162_7006_1_54 B)

omit g in
theorem ec27162_7006_1_99 :
    ∀ (B K : Real), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) K → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) B → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) K B)) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) K → @LT.lt.{0} Real Real.instLT B (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) K B) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT K (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) B → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) K B) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT K (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT B (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) K B)) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) K → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) B → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) K B)) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) K → @LE.le.{0} Real Real.instLE B (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) K B) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE K (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) B → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) K B) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE K (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE B (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) K B)) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) K → @LE.le.{0} Real Real.instLE K (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) K B) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) B → @LE.le.{0} Real Real.instLE B (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) K B) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) K B) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) K B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false K) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false B))) (@LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) K B) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) K B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false K) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false B))))))))))))) :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false K B

omit g in
theorem ec27162_7006_1_104 :
    ∀ (B K : Real), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) K → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) B → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) K B) :=
  fun (B K : Real) ↦ (ec27162_7006_1_99 B K).1

omit g in
@[reducible] noncomputable def ec27162_7006_1_177 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec27162_7006_1_95

omit g in
theorem ec27162_7006_1_314 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup.toScale A D κ H c B K g

omit g in
theorem ec27162_7006_1_506 :
    ∀ (H K : Real), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (Real.exp (ec27162_7006_1_486 H K))) (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec27162_7006_1_486 H K))) (ec27162_7006_1_486 H K)) :=
  fun (H K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec27162_7006_1_486 H K)

omit g in
theorem ec27162_7006_1_517 :
    ∀ (H K : Real), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec27162_7006_1_486 H K))) (ec27162_7006_1_486 H K) :=
  fun (H K : Real) ↦ (ec27162_7006_1_506 H K).2

omit g in
theorem ec27162_7006_1_520 :
    ∀ (H K : Real), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (Real.exp (ec27162_7006_1_486 H K)) :=
  fun (H K : Real) ↦ (ec27162_7006_1_506 H K).1

omit g in
theorem ec27162_7006_1_532 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) K :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale.oneK B K H (ec27162_7006_1_314 A D κ H c B K g)

omit g in
theorem ec27162_7006_1_555 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) H :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale.Hpos B K H (ec27162_7006_1_314 A D κ H c B K g)

omit g in
theorem ec27162_7006_1_572 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) K :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale.Kpos B K H (ec27162_7006_1_314 A D κ H c B K g)

omit g in
theorem ec27162_7006_1_582 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → @LE.le.{0} Real Real.instLE (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) (@OfNat.ofNat.{0} Nat (nat_lit 10) (instOfNatNat (nat_lit 10)))) B :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale.hB B K H (ec27162_7006_1_314 A D κ H c B K g)

omit g in
@[reducible] noncomputable def ec27162_7006_1_646 :
    Real → Real → Real :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec27162_7006_1_497 B K) ec27162_7006_1_85

omit g in
theorem ec27162_7006_1_766 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero K :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec27162_7006_1_157 K OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule (ec27162_7006_1_532 A D κ H c B K g)

omit g in
theorem ec27162_7006_1_809 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@Inv.inv.{0} Real Real.instInv ec27162_7006_1_693) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) Bool.false (nat_lit 1) (nat_lit 10) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.inv ec27162_7006_1_693 Bool.false (nat_lit 10) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))

omit g in
theorem ec27162_7006_1_850 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) ec27162_7006_1_693 ec27162_7006_1_123) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) Bool.false (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (nat_lit 10) ec27162_7006_1_123) (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (nat_lit 1) ec27162_7006_1_123) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.pow ec27162_7006_1_693 ec27162_7006_1_123 (nat_lit 10) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))

omit g in
theorem ec27162_7006_1_976 :
    ∀ (B K : Real), And (@LE.le.{0} Real Real.instLE (ec27162_7006_1_967 B K) (@Nat.cast.{0} Real Real.instNatCast (@Nat.ceil.{0} Real Real.semiring Real.partialOrder (@FloorRing.toFloorSemiring.{0} Real Real.instRing Real.linearOrder Real.instFloorRing) (ec27162_7006_1_967 B K)))) (And (@LT.lt.{0} Real Real.instLT (@Nat.cast.{0} Real Real.instNatCast (@Nat.ceil.{0} Real Real.semiring Real.partialOrder (@FloorRing.toFloorSemiring.{0} Real Real.instRing Real.linearOrder Real.instFloorRing) (ec27162_7006_1_967 B K))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (@Max.max.{0} Real Real.instMax (ec27162_7006_1_967 B K) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)))) (@LE.le.{0} Real Real.instLE (ec27162_7006_1_967 B K) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@Nat.cast.{0} Real Real.instNatCast (@Nat.ceil.{0} Real Real.semiring Real.partialOrder (@FloorRing.toFloorSemiring.{0} Real Real.instRing Real.linearOrder Real.instFloorRing) (ec27162_7006_1_967 B K))) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)))) :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_ceil (ec27162_7006_1_967 B K)

omit g in
theorem ec27162_7006_1_981 :
    ∀ (B K : Real), @LE.le.{0} Real Real.instLE (ec27162_7006_1_967 B K) (@Nat.cast.{0} Real Real.instNatCast (@Nat.ceil.{0} Real Real.semiring Real.partialOrder (@FloorRing.toFloorSemiring.{0} Real Real.instRing Real.linearOrder Real.instFloorRing) (ec27162_7006_1_967 B K))) :=
  fun (B K : Real) ↦ (ec27162_7006_1_976 B K).1

omit g in
theorem ec27162_7006_1_992 :
    ∀ (B K : Real), @LT.lt.{0} Real Real.instLT (@Nat.cast.{0} Real Real.instNatCast (@Nat.ceil.{0} Real Real.semiring Real.partialOrder (@FloorRing.toFloorSemiring.{0} Real Real.instRing Real.linearOrder Real.instFloorRing) (ec27162_7006_1_967 B K))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (@Max.max.{0} Real Real.instMax (ec27162_7006_1_967 B K) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne))) :=
  fun (B K : Real) ↦ (ec27162_7006_1_976 B K).2.1

omit g in
theorem ec27162_7006_1_1335 :
    ∀ (H K : Real), @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec27162_7006_1_512 H K)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec27162_7006_1_723 H K)) :=
  fun (H K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false (ec27162_7006_1_512 H K) (ec27162_7006_1_723 H K) (ec27162_7006_1_673 H K) (ec27162_7006_1_520 H K)

omit g in
theorem ec27162_7006_1_1363 :
    ∀ (H B K : Real), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec27162_7006_1_723 H K) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec27162_7006_1_723 H K) (ec27162_7006_1_1092 B K))) (And (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec27162_7006_1_723 H K) (ec27162_7006_1_1092 B K))) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@Nat.cast.{0} Real Real.instNatCast (ec27162_7006_1_1092 B K)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec27162_7006_1_723 H K)))) (And (@LE.le.{0} Real Real.instLE (@Nat.cast.{0} Real Real.instNatCast (ec27162_7006_1_1092 B K)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec27162_7006_1_723 H K) (ec27162_7006_1_1092 B K)) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne))) (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec27162_7006_1_723 H K) → @LE.le.{0} Real Real.instLE (ec27162_7006_1_723 H K) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@Nat.cast.{0} Real Real.instNatCast (ec27162_7006_1_1092 B K)) → @Eq.{1} Real (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec27162_7006_1_723 H K) (ec27162_7006_1_1092 B K)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))))) :=
  fun (H B K : Real) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.pow_rules Bool.false (ec27162_7006_1_723 H K) (ec27162_7006_1_1092 B K)).2

omit g in
theorem ec27162_7006_1_1374 :
    ∀ (H B K : Real), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec27162_7006_1_723 H K) (ec27162_7006_1_1092 B K))) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@Nat.cast.{0} Real Real.instNatCast (ec27162_7006_1_1092 B K)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec27162_7006_1_723 H K))) :=
  fun (H B K : Real) ↦ (ec27162_7006_1_1363 H B K).2.1

omit g in
theorem ec27162_7006_1_1387 :
    ∀ (H B K : Real), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec27162_7006_1_1129 B K) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec27162_7006_1_753 H K) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec27162_7006_1_1129 B K) (ec27162_7006_1_753 H K))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec27162_7006_1_1129 B K) → @LT.lt.{0} Real Real.instLT (ec27162_7006_1_753 H K) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec27162_7006_1_1129 B K) (ec27162_7006_1_753 H K)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec27162_7006_1_1129 B K) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec27162_7006_1_753 H K) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec27162_7006_1_1129 B K) (ec27162_7006_1_753 H K)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec27162_7006_1_1129 B K) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (ec27162_7006_1_753 H K) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec27162_7006_1_1129 B K) (ec27162_7006_1_753 H K))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec27162_7006_1_1129 B K) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec27162_7006_1_753 H K) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec27162_7006_1_1129 B K) (ec27162_7006_1_753 H K))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec27162_7006_1_1129 B K) → @LE.le.{0} Real Real.instLE (ec27162_7006_1_753 H K) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec27162_7006_1_1129 B K) (ec27162_7006_1_753 H K)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec27162_7006_1_1129 B K) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec27162_7006_1_753 H K) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec27162_7006_1_1129 B K) (ec27162_7006_1_753 H K)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec27162_7006_1_1129 B K) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (ec27162_7006_1_753 H K) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec27162_7006_1_1129 B K) (ec27162_7006_1_753 H K))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec27162_7006_1_1129 B K) → @LE.le.{0} Real Real.instLE (ec27162_7006_1_1129 B K) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec27162_7006_1_1129 B K) (ec27162_7006_1_753 H K)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec27162_7006_1_753 H K) → @LE.le.{0} Real Real.instLE (ec27162_7006_1_753 H K) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec27162_7006_1_1129 B K) (ec27162_7006_1_753 H K)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec27162_7006_1_1129 B K) (ec27162_7006_1_753 H K)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec27162_7006_1_1129 B K) (ec27162_7006_1_753 H K))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec27162_7006_1_1129 B K)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec27162_7006_1_753 H K)))) (@LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec27162_7006_1_1129 B K) (ec27162_7006_1_753 H K)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec27162_7006_1_1129 B K) (ec27162_7006_1_753 H K))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec27162_7006_1_1129 B K)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec27162_7006_1_753 H K)))))))))))))) :=
  fun (H B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec27162_7006_1_1129 B K) (ec27162_7006_1_753 H K)

omit g in
@[reducible] noncomputable def ec27162_7006_1_1428 :
    Real → Real → Real → Real :=
  fun (H B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec27162_7006_1_1151 B K) (ec27162_7006_1_782 H K)

omit g in
theorem ec27162_7006_1_1827 :
    ∀ (H B K : Real), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec27162_7006_1_1437 H B K)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec27162_7006_1_1436 H B K)) :=
  fun (H B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.false (ec27162_7006_1_1437 H B K) (ec27162_7006_1_1436 H B K) (ec27162_7006_1_1344 H B K)

omit g in
theorem ec27162_7006_1_2059 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → @LE.le.{0} Real Real.instLE (ec27162_7006_1_723 H K) (ec27162_7006_1_978 H K) :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ @Eq.mpr.{0} (@LE.le.{0} Real Real.instLE (ec27162_7006_1_723 H K) (ec27162_7006_1_978 H K)) (@LE.le.{0} Real Real.instLE (ec27162_7006_1_723 H K) (ec27162_7006_1_994 H K)) ((by (try delta Real.instNatCast); exact (@ec27162_7006_1_14 (ec27162_7006_1_82 (@instHMul.{0} Real (@Distrib.toMul.{0} Real ec27162_7006_1_205)) (ec27162_7006_1_2 (ec27162_7006_1_40 (@AddMonoidWithOne.toNatCast.{0} Real (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} Real (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Real ec27162_7006_1_65))) ec27162_7006_1_508)) (ec27162_7006_1_512 H K)) (ec27162_7006_1_994 H K) (fun (_a : Real) ↦ @LE.le.{0} Real Real.instLE (ec27162_7006_1_723 H K) _a) (@two_mul.{0} Real ec27162_7006_1_65 (ec27162_7006_1_512 H K))))) (@LE.le.trans.{0} Real ec27162_7006_1_425 (ec27162_7006_1_780 H K) (ec27162_7006_1_964 H K) (ec27162_7006_1_994 H K) (@LT.lt.le.{0} Real ec27162_7006_1_425 (ec27162_7006_1_780 H K) (ec27162_7006_1_964 H K) (@Int.ceil_lt_add_one.{0} Real Real.instRing Real.linearOrder Real.instFloorRing Real.instIsOrderedRing (ec27162_7006_1_512 H K))) (@add_le_add.{0} Real ec27162_7006_1_195 Real.instPreorder (@IsOrderedAddMonoid.toAddLeftMono.{0} Real Real.instAddCommMonoid Real.instPreorder Real.instIsOrderedAddMonoid) (@IsOrderedAddMonoid.toAddRightMono.{0} Real Real.instAddCommMonoid Real.instPreorder Real.instIsOrderedAddMonoid) (ec27162_7006_1_512 H K) (ec27162_7006_1_512 H K) ec27162_7006_1_505 (ec27162_7006_1_512 H K) (@le_rfl.{0} Real Real.instPreorder (ec27162_7006_1_512 H K)) (@Real.one_le_exp (ec27162_7006_1_486 H K) (@div_nonneg.{0} Real ec27162_7006_1_218 Real.partialOrder (@PosMulReflectLE.toPosMulReflectLT.{0} Real ec27162_7006_1_32 Real.partialOrder (@PosMulStrictMono.toPosMulReflectLE.{0} Real (@MulZeroClass.toMul.{0} Real ec27162_7006_1_32) (@MulZeroClass.toZero.{0} Real ec27162_7006_1_32) Real.linearOrder (@IsStrictOrderedRing.toPosMulStrictMono.{0} Real Real.semiring Real.partialOrder Real.instIsStrictOrderedRing))) H K (@ec27162_7006_1_376 H (ec27162_7006_1_555 A D κ H c B K g)) (@ec27162_7006_1_376 K (ec27162_7006_1_572 A D κ H c B K g))))))

omit g in
@[reducible] noncomputable def ec27162_8072_1_3854 :
    Real → Real → Real :=
  fun (H K : Real) ↦ ec27162_8072_1_3595 H K

omit g in
@[reducible] noncomputable def ec27162_8072_1_4047 :
    Real → Real → Real :=
  fun (H K : Real) ↦ ec27162_8072_1_3854 H K

omit g in
@[reducible] noncomputable def ec27162_8072_1_4413 :
    Real → Real → Real :=
  fun (H K : Real) ↦ ec27162_8072_1_3972 H K

omit g in
@[reducible] noncomputable def ec27162_8072_1_4441 :
    Real → Real → Real :=
  fun (H K : Real) ↦ ec27162_8072_1_4047 H K

omit g in
@[reducible] noncomputable def ec27162_8072_1_4444 :
    Real → Real → Real :=
  fun (H K : Real) ↦ ec27162_8072_1_3984 H K

omit g in
@[reducible] noncomputable def ec27162_8072_1_4797 :
    Real → Real → Real :=
  fun (H K : Real) ↦ ec27162_8072_1_4441 H K

omit g in
@[reducible] noncomputable def ec27162_8072_1_5065 :
    Real → Real → Real :=
  fun (H K : Real) ↦ ec27162_8072_1_4797 H K

omit g in
@[reducible] noncomputable def ec27162_8072_1_5461 :
    Real → Real → Real :=
  fun (H K : Real) ↦ ec27162_8072_1_5065 H K

omit g in
@[reducible] noncomputable def ec27162_8072_1_5674 :
    Real → Real → Real :=
  fun (H K : Real) ↦ ec27162_8072_1_5461 H K

omit g in
@[reducible] noncomputable def ec27162_8072_1_6036 :
    Real → Real → Real :=
  fun (H K : Real) ↦ ec27162_8072_1_5674 H K

omit g in
@[reducible] noncomputable def ec27162_8072_1_6219 :
    Real → Real → Real :=
  fun (H K : Real) ↦ ec27162_8072_1_6036 H K

omit g in
@[reducible] noncomputable def ec27162_8072_1_6474 :
    Real → Real → Real :=
  fun (H K : Real) ↦ ec27162_8072_1_6219 H K

omit g in
@[reducible] noncomputable def ec27162_8072_1_6664 :
    Real → Real → Real :=
  fun (H K : Real) ↦ ec27162_8072_1_6474 H K

omit g in
@[reducible] noncomputable def ec27162_8072_1_6795 :
    Real → Real → Real :=
  fun (H K : Real) ↦ ec27162_8072_1_6664 H K

omit g in
@[reducible] noncomputable def ec27162_8072_1_7007 :
    Real → Real → Real :=
  fun (H K : Real) ↦ ec27162_8072_1_6795 H K

omit g in
@[reducible] noncomputable def ec27162_8072_1_7234 :
    Real → Real → Real :=
  fun (H K : Real) ↦ ec27162_8072_1_7007 H K

omit g in
@[reducible] noncomputable def ec27162_8072_1_7419 :
    Real → Real → Real :=
  fun (H K : Real) ↦ ec27162_8072_1_7234 H K

omit g in
@[reducible] noncomputable def ec27162_8072_1_7427 :
    Real → Real → Real :=
  fun (B T : Real) ↦ ec27162_8072_1_7169 B T

omit g in
@[reducible] noncomputable def ec27162_8072_1_7674 :
    Real → Real → Real :=
  fun (H K : Real) ↦ ec27162_8072_1_7419 H K

omit g in
@[reducible] noncomputable def ec27162_8072_1_7711 :
    Real → Real → Real :=
  fun (B T : Real) ↦ ec27162_8072_1_7427 B T

omit g in
@[reducible] noncomputable def ec27162_8072_1_7721 :
    Real → Real → Real :=
  fun (B T : Real) ↦ ec27162_8072_1_7711 B T

omit g in
@[reducible] noncomputable def ec27162_8072_1_7731 :
    Real → Real → Real :=
  fun (B T : Real) ↦ ec27162_8072_1_7721 B T

omit g in
@[reducible] noncomputable def ec27162_8072_1_7739 :
    Real → Real → Real :=
  fun (B T : Real) ↦ ec27162_8072_1_7731 B T

omit g in
@[reducible] noncomputable def ec27162_8072_1_7740 :
    Real → Real → Real :=
  fun (B T : Real) ↦ ec27162_8072_1_7739 B T

/-! ## Lift -/

end OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_MatrixApprox_Basic
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0
attribute [-simp] _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Elementary matrix-approximation lemmas

See `Near.mul` for a product rule that only needs norm bounds on
one side of both approximations, e.g., `A` and `B` but not `A'` or `B'`.
-/

section

noncomputable section

namespace OAI.NumberTheory.Transcendence.MatrixApprox

open Matrix
open Real (exp log)

variable {m n p q ι K : Type*} {r s a b : ℝ} {A A' B B' : Matrix m n K}

section rank

variable [Field K] [Fintype n]

namespace LowRank

theorem of_rows [Fintype m] (P : m → Prop) [DecidablePred P]
    (h : ∀ i j, ¬P i → A i j = 0) :
    LowRank (Fintype.card {i // P i}) A := by
  simpa using (of_cols (A:=Aᵀ) P (fun i j => h j i)).transpose

end LowRank
end rank

end OAI.NumberTheory.Transcendence.MatrixApprox
end
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_TransportParameters
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat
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

theorem ec74239_1451_1_22 :
    ∀ (n : Nat) (x y : Real), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false n y) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLe Bool.false Bool.false Bool.false (nat_lit 0)

theorem ec74239_1830_1_56 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) ec74239_1830_1_39 ec74239_1830_1_14) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) Bool.false (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (nat_lit 10) ec74239_1830_1_14) (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (nat_lit 1) ec74239_1830_1_14) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.pow ec74239_1830_1_39 ec74239_1830_1_14 (nat_lit 10) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_Padding
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Encoding masks by padded lists

At the target, multiply every mask on the left by the elements of the
padding list. At a helper, first take a small representative modulo
`ℓ^s`. This encoding preserves approximate matches. For a product of
masks the chosen representative may differ from the product of the two
representatives. The padding list supplies a transport between congruent
small representatives in both directions.
-/

section

noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport

open OAI.NumberTheory.ABC.Transport OAI.NumberTheory.ABC.Decoder

variable {P : ProbeParameters}
  {L : ℝ}

@[reducible] noncomputable def ec69537_1574_1_30 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec69537_1574_1_16

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end
end


