-- Prove2me | Definitions.hex_d1.hex_55.Def_OAIQ844VE063
-- name    : OAIQ844VE063
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T17:10:47.288705+00:00
-- url     : https://prove2.me/theorems/d1555431-a11e-5527-8702-7552111ca65b
-- title:
--   Definitions bundle OAIQ844VE063 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 75 declarations of OpenAI's Lean: 28 definitions and 47 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_3569_1_191`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup.ec27162_3608_1_25`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup.ec27162_3608_1_29`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup.ec27162_3608_1_30`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup.ec27162_3608_1_31`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup.ec27162_3608_1_32`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup.ec27162_3608_1_34`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup.ec27162_3608_1_35`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup.ec27162_3608_1_37`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup.ec27162_3608_1_39`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup.ec27162_3608_1_41`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup.ec27162_3608_1_44`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup.ec27162_3608_1_45`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup.ec27162_3608_1_47`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup.ec27162_3608_1_49`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup.ec27162_3608_1_50`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup.ec27162_3608_1_55`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup.ec27162_3608_1_56`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup.ec27162_3608_1_58`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup.ec27162_3608_1_64`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup.ec27162_3608_1_73`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup.ec27162_3608_1_76`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup.ec27162_3608_1_81`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_10641_1_347`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_10641_1_369`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_10641_1_370`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_10641_1_373`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec74239_1292_1_120`.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Jacobian_GluingCorrection`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/GluingCorrection.lean), [`EffectiveVojta_Jacobian_ShortRows`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/ShortRows.lean), [`EffectiveVojta_Obstruction_TransportParameters`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/TransportParameters.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE028`, `OAIQ844VE031`, `OAIQ844VE032`, `OAIQ844VE033`, `OAIQ844VE034`, `OAIQ844VE037` and `OAIQ844VE038` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE094` and `OAIQ844VE095`.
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
import Definitions.hex_0c.hex_9c.Def_OAIQ844VE028
import Definitions.hex_17.hex_d9.Def_OAIQ844VE031
import Definitions.hex_ae.hex_ab.Def_OAIQ844VE032
import Definitions.hex_f9.hex_10.Def_OAIQ844VE033
import Definitions.hex_72.hex_a2.Def_OAIQ844VE034
import Definitions.hex_9a.hex_85.Def_OAIQ844VE037
import Definitions.hex_4c.hex_bc.Def_OAIQ844VE038

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_GluingCorrection
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk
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
@[reducible] noncomputable def ec73929_3569_1_191 :
    Real → Real :=
  fun (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec73929_3569_1_189 B)

omit g [Fact p.Prime] in
theorem ec73929_4665_1_80 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) ec73929_4665_1_59 ec73929_4665_1_15) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) Bool.false (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (nat_lit 10) ec73929_4665_1_15) (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (nat_lit 1) ec73929_4665_1_15) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.pow ec73929_4665_1_59 ec73929_4665_1_15 (nat_lit 10) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))

end

/-! ## Single correction -/

/-! ## Correcting -/

end Augmented

end OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_ShortRows
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk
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

namespace Setup

include g

omit g in
theorem ec27162_3608_1_8 :
    ∀ (A : Real), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (Real.exp (OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.cut A))) (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.cut A))) (OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.cut A)) :=
  fun (A : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.cut A)

omit g in
theorem ec27162_3608_1_17 :
    ∀ (A : Real), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (Real.exp (ec27162_3608_1_10 A))) (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec27162_3608_1_10 A))) (ec27162_3608_1_10 A)) :=
  fun (A : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec27162_3608_1_10 A)

omit g in
theorem ec27162_3608_1_18 :
    ∀ (A : Real), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (Real.exp (ec27162_3608_1_10 A)) :=
  fun (A : Real) ↦ (ec27162_3608_1_17 A).1

omit g in
@[reducible] noncomputable def ec27162_3608_1_25 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_3608_1_21

omit g in
@[reducible] noncomputable def ec27162_3608_1_29 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_3608_1_24

omit g in
@[reducible] noncomputable def ec27162_3608_1_30 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_3608_1_24

omit g in
@[reducible] noncomputable def ec27162_3608_1_31 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_3608_1_21

omit g in
@[reducible] noncomputable def ec27162_3608_1_32 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec27162_3608_1_14

omit g in
@[reducible] noncomputable def ec27162_3608_1_34 :
    Nat :=
  ec27162_3608_1_29 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_3608_1_35 :
    Nat :=
  ec27162_3608_1_31 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_3608_1_37 :
    Nat :=
  ec27162_3608_1_25 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_3608_1_39 :
    Nat :=
  ec27162_3608_1_30 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_3608_1_41 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_3608_1_38

omit g in
@[reducible] noncomputable def ec27162_3608_1_44 :
    Nat :=
  ec27162_3608_1_29 ec27162_3608_1_0

omit g in
@[reducible] noncomputable def ec27162_3608_1_45 :
    Nat :=
  ec27162_3608_1_41 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_3608_1_47 :
    Nat :=
  Nat.mul (nat_lit 10000000000) ec27162_3608_1_35

omit g in
theorem ec27162_3608_1_48 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → @LE.le.{0} Real Real.instLE (Real.exp (Real.exp (OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.cut A))) B :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup.sep A D κ H c B K g

omit g in
@[reducible] noncomputable def ec27162_3608_1_49 :
    Nat :=
  Nat.add (nat_lit 0) ec27162_3608_1_37

omit g in
@[reducible] noncomputable def ec27162_3608_1_50 :
    Nat :=
  Nat.add (nat_lit 0) ec27162_3608_1_34

omit g in
theorem ec27162_3608_1_52 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → @LE.le.{0} Real Real.instLE (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) (@OfNat.ofNat.{0} Nat (nat_lit 10) (instOfNatNat (nat_lit 10)))) A :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup.hA A D κ H c B K g

omit g in
theorem ec27162_3608_1_53 :
    ∀ (A : Real), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) ec27162_3608_1_28 (OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.cut A)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec27162_3608_1_28 (OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.cut A)) :=
  fun (A : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.add_rule ec27162_3608_1_28 (OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.cut A)

omit g in
@[reducible] noncomputable def ec27162_3608_1_55 :
    Nat :=
  ec27162_3608_1_25 ec27162_3608_1_3

omit g in
@[reducible] noncomputable def ec27162_3608_1_56 :
    Nat :=
  Nat.mul (nat_lit 100) ec27162_3608_1_44

omit g in
@[reducible] noncomputable def ec27162_3608_1_58 :
    Nat :=
  ec27162_3608_1_41 ec27162_3608_1_1

omit g in
@[reducible] noncomputable def ec27162_3608_1_64 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 9999999999)) ec27162_3608_1_49

omit g in
@[reducible] noncomputable def ec27162_3608_1_73 :
    Nat :=
  Nat.add ec27162_3608_1_39 ec27162_3608_1_56

omit g in
@[reducible] noncomputable def ec27162_3608_1_76 :
    Nat :=
  Nat.add ec27162_3608_1_47 ec27162_3608_1_55

omit g in
theorem ec27162_3608_1_78 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero B :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec27162_3608_1_12 A) B (ec27162_3608_1_18 A) (ec27162_3608_1_48 A D κ H c B K g)

omit g in
@[reducible] noncomputable def ec27162_3608_1_81 :
    Nat :=
  Nat.add ec27162_3608_1_45 ec27162_3608_1_58

omit g in
theorem ec27162_3608_1_119 :
    ∀ (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404) ec27162_3608_1_24 (ec27162_3608_1_103 B) ec27162_3608_1_24 (ec27162_3608_1_103 B) :=
  fun (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 404) ec27162_3608_1_24 (ec27162_3608_1_103 B)

omit g in
theorem ec27162_3608_1_121 :
    ∀ (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404) ec27162_3608_1_24 (ec27162_3608_1_103 B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 404) ec27162_3608_1_24 (ec27162_3608_1_103 B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_3608_1_24 d) :=
  fun (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 404) ec27162_3608_1_24 (ec27162_3608_1_103 B)

omit g in
theorem ec27162_3608_1_122 :
    ∀ (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404) ec27162_3608_1_24 (ec27162_3608_1_103 B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 404) ec27162_3608_1_24 (ec27162_3608_1_103 B)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_3608_1_24 d) :=
  fun (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 404) ec27162_3608_1_24 (ec27162_3608_1_103 B)

omit g in
theorem ec27162_3608_1_125 :
    ∀ (A : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec27162_3608_1_38 (ec27162_3608_1_101 A) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec27162_3608_1_38 (ec27162_3608_1_101 A) d t :=
  fun (A : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 12) ec27162_3608_1_38 (ec27162_3608_1_101 A)

omit g in
theorem ec27162_3608_1_126 :
    ∀ (A : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec27162_3608_1_38 (ec27162_3608_1_101 A) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec27162_3608_1_38 (ec27162_3608_1_101 A)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_3608_1_38 d) :=
  fun (A : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 12) ec27162_3608_1_38 (ec27162_3608_1_101 A)

omit g in
theorem ec27162_3608_1_127 :
    ∀ (A : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec27162_3608_1_38 (ec27162_3608_1_101 A) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec27162_3608_1_38 (ec27162_3608_1_101 A)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_3608_1_38 d) :=
  fun (A : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 12) ec27162_3608_1_38 (ec27162_3608_1_101 A)

omit g in
theorem ec27162_3608_1_129 :
    ∀ (A : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec27162_3608_1_38 (ec27162_3608_1_101 A) ec27162_3608_1_38 (ec27162_3608_1_101 A) :=
  fun (A : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 12) ec27162_3608_1_38 (ec27162_3608_1_101 A)

omit g in
theorem ec27162_3608_1_131 :
    ∀ (A : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_3608_1_130 A) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_3608_1_130 A) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_3608_1_130 A) (Nat.add k l) (Bool.or s t) :=
  fun (A : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec27162_3608_1_130 A)

omit g in
theorem ec27162_3608_1_132 :
    ∀ (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_3608_1_130 A) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (A : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec27162_3608_1_130 A)

omit g in
theorem ec27162_3608_1_143 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec27162_3608_1_21 ec27162_3608_1_135 ec27162_3608_1_21 ec27162_3608_1_135 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 40000000004) ec27162_3608_1_21 ec27162_3608_1_135

omit g in
theorem ec27162_3608_1_147 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec27162_3608_1_21 ec27162_3608_1_135 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec27162_3608_1_21 ec27162_3608_1_135) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_3608_1_21 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 40000000004) ec27162_3608_1_21 ec27162_3608_1_135

omit g in
theorem ec27162_3608_1_148 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec27162_3608_1_21 ec27162_3608_1_135 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec27162_3608_1_21 ec27162_3608_1_135) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_3608_1_21 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 40000000004) ec27162_3608_1_21 ec27162_3608_1_135

omit g in
theorem ec27162_3608_1_168 :
    @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (nat_lit 0) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) ec27162_3608_1_96) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 10000000000) ec27162_3608_1_28)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec27162_3608_1_96 ec27162_3608_1_28 Bool.false (nat_lit 10000000000) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.pow ec27162_3608_1_75 ec27162_3608_1_19 (nat_lit 10) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10)))

omit g in
theorem ec27162_3608_1_203 :
    ∀ (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404) ec27162_3608_1_24 (ec27162_3608_1_103 B) ec27162_3608_1_0 (ec27162_3608_1_27 B) :=
  fun (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 404) ec27162_3608_1_24 (ec27162_3608_1_103 B) ec27162_3608_1_0 (ec27162_3608_1_90 B) (ec27162_3608_1_27 B) (ec27162_3608_1_119 B)

omit g in
theorem ec27162_3608_1_205 :
    ∀ (A : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec27162_3608_1_38 (ec27162_3608_1_101 A) ec27162_3608_1_22 (ec27162_3608_1_72 A) :=
  fun (A : Real) ↦ ec27162_3608_1_125 A ec27162_3608_1_22 (ec27162_3608_1_68 A) (ec27162_3608_1_72 A) (ec27162_3608_1_129 A)

omit g in
theorem ec27162_3608_1_220 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec27162_3608_1_21 ec27162_3608_1_135 ec27162_3608_1_3 ec27162_3608_1_62 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 40000000004) ec27162_3608_1_21 ec27162_3608_1_135 ec27162_3608_1_3 ec27162_3608_1_96 ec27162_3608_1_62 ec27162_3608_1_143

omit g in
theorem ec27162_3608_1_226 :
    ∀ (A : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec27162_3608_1_38 (ec27162_3608_1_101 A) ec27162_3608_1_1 ec27162_3608_1_60 :=
  fun (A : Real) ↦ ec27162_3608_1_125 A ec27162_3608_1_1 (OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.cut A) ec27162_3608_1_60 (ec27162_3608_1_205 A)

omit g in
theorem ec27162_3608_1_259 :
    ∀ (A B : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_3608_1_255 A B) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_3608_1_255 A B) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_3608_1_255 A B) (Nat.add k l) (Bool.or s t) :=
  fun (A B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec27162_3608_1_255 A B)

omit g in
theorem ec27162_3608_1_260 :
    ∀ (A B x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_3608_1_255 A B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_3608_1_255 A B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (A B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec27162_3608_1_255 A B)

omit g in
theorem ec27162_3608_1_261 :
    ∀ (A B x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_3608_1_255 A B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_3608_1_255 A B) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_3608_1_255 A B) (Nat.add k l) Bool.false :=
  fun (A B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec27162_3608_1_255 A B)

omit g in
theorem ec27162_3608_1_262 :
    ∀ (A B x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_3608_1_255 A B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_3608_1_255 A B) y l → @Eq.{1} Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_3608_1_255 A B) (Nat.add k l) Bool.false :=
  fun (A B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec27162_3608_1_255 A B)

omit g in
theorem ec27162_3608_1_263 :
    ∀ (A B x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_3608_1_255 A B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_3608_1_255 A B) y l → @Eq.{1} Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_3608_1_255 A B) (Nat.add k l) Bool.false :=
  fun (A B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec27162_3608_1_255 A B)

omit g in
theorem ec27162_3608_1_265 :
    ∀ (A B : Real) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_3608_1_255 A B) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_3608_1_255 A B) (Nat.mul (Nat.succ n) k) s :=
  fun (A B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec27162_3608_1_255 A B)

omit g in
theorem ec27162_3608_1_266 :
    ∀ (A B x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_3608_1_255 A B) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_3608_1_255 A B) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_3608_1_255 A B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (A B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec27162_3608_1_255 A B)

omit g in
theorem ec27162_3608_1_267 :
    ∀ (A B x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_3608_1_255 A B) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_3608_1_255 A B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (A B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec27162_3608_1_255 A B)

omit g in
theorem ec27162_3608_1_274 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero A :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec27162_3608_1_96 A (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 40000000004) ec27162_3608_1_21 ec27162_3608_1_135 (Nat.add ec27162_3608_1_64 ec27162_3608_1_76) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec27162_3608_1_96 (nat_lit 0) (ec27162_3608_1_31 ec27162_3608_1_3) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec27162_3608_1_145) (ec27162_3608_1_147 ec27162_3608_1_3 ec27162_3608_1_96 ec27162_3608_1_62 ec27162_3608_1_143) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec27162_3608_1_145 ec27162_3608_1_64 ec27162_3608_1_76 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec27162_3608_1_145 ec27162_3608_1_49 Bool.true (nat_lit 9999999999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec27162_3608_1_145 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec27162_3608_1_28 (nat_lit 0) ec27162_3608_1_37 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec27162_3608_1_145) (ec27162_3608_1_148 (nat_lit 1) ec27162_3608_1_28 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004)) ec27162_3608_1_220) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec27162_3608_1_145 ec27162_3608_1_42 ec27162_3608_1_96 ec27162_3608_1_47 ec27162_3608_1_55 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec27162_3608_1_145 ec27162_3608_1_28 ec27162_3608_1_35 (nat_lit 10000000000) (ec27162_3608_1_147 (nat_lit 1) ec27162_3608_1_28 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004)) ec27162_3608_1_220)) (ec27162_3608_1_148 ec27162_3608_1_3 ec27162_3608_1_96 ec27162_3608_1_62 ec27162_3608_1_143) ec27162_3608_1_168))) (ec27162_3608_1_52 A D κ H c B K g)

omit g in
theorem ec27162_3608_1_430 :
    ∀ (A B : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_3608_1_255 A B) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_3608_1_255 A B) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_3608_1_255 A B) (Nat.add k l) (Bool.or s t) :=
  fun (A B : Real) ↦ ec27162_3608_1_259 A B

omit g in
theorem ec27162_3608_1_431 :
    ∀ (A B : Real) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_3608_1_255 A B) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_3608_1_255 A B) (Nat.mul (Nat.succ n) k) s :=
  fun (A B : Real) ↦ ec27162_3608_1_265 A B

end Setup

include g

/-! ## Target -/

/-! ## Lift -/

omit g in
theorem ec27162_10641_1_44 :
    ∀ (B J : Real), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) B → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) J → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) B J)) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) B → @LT.lt.{0} Real Real.instLT J (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) B J) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT B (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) J → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) B J) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT B (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT J (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) B J)) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) B → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) J → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) B J)) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) B → @LE.le.{0} Real Real.instLE J (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) B J) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE B (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) J → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) B J) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE B (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE J (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) B J)) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) B → @LE.le.{0} Real Real.instLE B (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) B J) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) J → @LE.le.{0} Real Real.instLE J (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) B J) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) B J) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) B J)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false B) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false J))) (@LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) B J) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) B J)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false B) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false J))))))))))))) :=
  fun (B J : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false B J

omit g in
theorem ec27162_10641_1_143 :
    ∀ (B : Real), @LE.le.{0} Real Real.instLE B (ec27162_10641_1_42 B) :=
  fun (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe (ec27162_10641_1_42 B) B (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false B).2

omit g in
theorem ec27162_10641_1_181 :
    ∀ (B J : Real), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (Real.exp (ec27162_10641_1_149 B J))) (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec27162_10641_1_149 B J))) (ec27162_10641_1_149 B J)) :=
  fun (B J : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec27162_10641_1_149 B J)

omit g in
theorem ec27162_10641_1_190 :
    ∀ (B J : Real), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (Real.exp (ec27162_10641_1_149 B J)) :=
  fun (B J : Real) ↦ (ec27162_10641_1_181 B J).1

omit g in
theorem ec27162_10641_1_241 :
    ∀ (H B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero K :=
  fun (H B K : Real) (h : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (Real.exp B) K (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false B).1 (ec27162_10641_1_67 H B K h)

omit g in
theorem ec27162_10641_1_271 :
    ∀ (B J : Real) (L : Nat), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec27162_10641_1_178 B J) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec27162_10641_1_178 B J) L)) (And (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec27162_10641_1_178 B J) L)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@Nat.cast.{0} Real Real.instNatCast L) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec27162_10641_1_178 B J)))) (And (@LE.le.{0} Real Real.instLE (@Nat.cast.{0} Real Real.instNatCast L) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec27162_10641_1_178 B J) L) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne))) (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec27162_10641_1_178 B J) → @LE.le.{0} Real Real.instLE (ec27162_10641_1_178 B J) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@Nat.cast.{0} Real Real.instNatCast L) → @Eq.{1} Real (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec27162_10641_1_178 B J) L) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))))) :=
  fun (B J : Real) (L : Nat) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.pow_rules Bool.false (ec27162_10641_1_178 B J) L).2

omit g in
@[reducible] noncomputable def ec27162_10641_1_347 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@OfNat.ofNat.{0} Real (nat_lit 2) (@instOfNatAtLeastTwo.{0} Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))

omit g in
@[reducible] noncomputable def ec27162_10641_1_369 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec27162_10641_1_347

omit g in
@[reducible] noncomputable def ec27162_10641_1_370 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec27162_10641_1_347

omit g in
@[reducible] noncomputable def ec27162_10641_1_373 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec27162_10641_1_347

omit g in
theorem ec27162_10641_1_454 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) ec27162_10641_1_333 ec27162_10641_1_78) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) Bool.false (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (nat_lit 10) ec27162_10641_1_78) (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (nat_lit 1) ec27162_10641_1_78) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.pow ec27162_10641_1_333 ec27162_10641_1_78 (nat_lit 10) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))

omit g in
theorem ec27162_10641_1_641 :
    ∀ (B J : Real) (L : Nat), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec27162_10641_1_561 B J L) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec27162_10641_1_178 B J) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec27162_10641_1_561 B J L) (ec27162_10641_1_178 B J))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec27162_10641_1_561 B J L) → @LT.lt.{0} Real Real.instLT (ec27162_10641_1_178 B J) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec27162_10641_1_561 B J L) (ec27162_10641_1_178 B J)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec27162_10641_1_561 B J L) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec27162_10641_1_178 B J) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec27162_10641_1_561 B J L) (ec27162_10641_1_178 B J)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec27162_10641_1_561 B J L) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (ec27162_10641_1_178 B J) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec27162_10641_1_561 B J L) (ec27162_10641_1_178 B J))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec27162_10641_1_561 B J L) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec27162_10641_1_178 B J) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec27162_10641_1_561 B J L) (ec27162_10641_1_178 B J))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec27162_10641_1_561 B J L) → @LE.le.{0} Real Real.instLE (ec27162_10641_1_178 B J) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec27162_10641_1_561 B J L) (ec27162_10641_1_178 B J)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec27162_10641_1_561 B J L) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec27162_10641_1_178 B J) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec27162_10641_1_561 B J L) (ec27162_10641_1_178 B J)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec27162_10641_1_561 B J L) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (ec27162_10641_1_178 B J) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec27162_10641_1_561 B J L) (ec27162_10641_1_178 B J))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec27162_10641_1_561 B J L) → @LE.le.{0} Real Real.instLE (ec27162_10641_1_561 B J L) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec27162_10641_1_561 B J L) (ec27162_10641_1_178 B J)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec27162_10641_1_178 B J) → @LE.le.{0} Real Real.instLE (ec27162_10641_1_178 B J) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec27162_10641_1_561 B J L) (ec27162_10641_1_178 B J)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec27162_10641_1_561 B J L) (ec27162_10641_1_178 B J)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec27162_10641_1_561 B J L) (ec27162_10641_1_178 B J))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec27162_10641_1_561 B J L)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec27162_10641_1_178 B J)))) (@LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec27162_10641_1_561 B J L) (ec27162_10641_1_178 B J)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec27162_10641_1_561 B J L) (ec27162_10641_1_178 B J))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec27162_10641_1_561 B J L)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec27162_10641_1_178 B J)))))))))))))) :=
  fun (B J : Real) (L : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec27162_10641_1_561 B J L) (ec27162_10641_1_178 B J)

omit g in
theorem ec27162_10641_1_717 :
    @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (nat_lit 0) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) ec27162_10641_1_522) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 10000000000) ec27162_10641_1_81)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec27162_10641_1_522 ec27162_10641_1_81 Bool.false (nat_lit 10000000000) (nat_lit 0) ec27162_10641_1_454

end OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_TransportParameters
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk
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

@[reducible] noncomputable def ec74239_1292_1_120 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec74239_1292_1_116

theorem ec74239_1364_1_55 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) ec74239_1364_1_40 ec74239_1364_1_13) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) Bool.false (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (nat_lit 10) ec74239_1364_1_13) (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (nat_lit 1) ec74239_1364_1_13) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.pow ec74239_1364_1_40 ec74239_1364_1_13 (nat_lit 10) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))

theorem ec74239_1451_1_70 :
    @LE.le.{0} Real Real.instLE ec74239_1451_1_39 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe ec74239_1451_1_39 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule Bool.false)

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end
end


