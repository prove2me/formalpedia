-- Prove2me | Definitions.hex_cb.hex_e1.Def_OAIQ842AE023
-- name    : OAIQ842AE023
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T01:44:58.617924+00:00
-- url     : https://prove2.me/theorems/cbe1213b-951e-5847-8572-8a5881ec31ec
-- title:
--   Definitions bundle OAIQ842AE023 of the split of OpenAI, The abc conjecture
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.ABC.Effective.log_radical_bound`, `OAI.NumberTheory.ABC.Effective.explicit_abc_bound`, `OAI.NumberTheory.ABC.Effective.strict_cutoff`, `OAI.NumberTheory.ABC.Effective.optimal_multiplier`, `OAI.NumberTheory.ABC.Effective.primrec_maximizers` and `OAI.NumberTheory.ABC.Effective.primrec_optimum`, carved from OpenAI's openai/math development (OpenAI, *The abc conjecture*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 762 declarations of OpenAI's Lean: 762 definitions. The definitions and types are `OAI.NumberTheory.ABC.Effective.Fold.ec83087_5791_1_4305`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_5791_1_4307`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_5791_1_4308`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_5791_1_4309`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_5791_1_4310`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_5791_1_4311`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_5791_1_4312`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_5791_1_4313`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_5791_1_4314`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_5791_1_4315`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_5791_1_4316`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_5791_1_4317`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_5791_1_4318`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_5791_1_4319`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_5791_1_4320`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_5791_1_4321`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_5791_1_4322`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_5791_1_4323`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_5791_1_4324`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_5791_1_4325`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_5791_1_4326`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_5791_1_4327`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_5791_1_4328`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_5791_1_4331`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_5791_1_4333`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_5791_1_4336`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_5791_1_4338`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_5791_1_4339`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_5791_1_4340`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_5791_1_4341`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_5791_1_4342`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_5791_1_4343`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_5791_1_4344`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_5791_1_4345`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_5791_1_4346`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_5791_1_4347`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_5791_1_4348`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_5791_1_4349`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_5791_1_4350`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_5791_1_4351` and 722 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`ABC_Effective_Fold_CongruenceBridge`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ABC/Effective/Fold/CongruenceBridge.lean).
--
--   **Imports.** It imports the bundle `OAIQ842AE012` of this split.
--
--   **Imported by** (directly, in this split): the bundle `OAIQ842AE015`.
-- source:
--   OpenAI, The abc conjecture, OpenAI Math Release, December 11, 2026, https://github.com/openai/math (result family 383; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/The-abc-conjecture-December-11-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/NumberTheory at commit 0a7d702

import Lean
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Algebra.Group.Pointwise.Set.ListOfFn
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.Roots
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
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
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
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.GCongr
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_0e.hex_d7.Def_OAIQ842AE012

section
-- module Solutions.OAIQ842AE.ABC_Effective_Fold_CongruenceBridge
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Congruence bridge for padded masks

For small masks `x` and `y` congruent modulo `ℓ^s`, write `x⁻¹ * y`
as a word with small shifts divisible by `ℓ` as in `IntegralWord`.
Each letter gives a Hermite move on a repeated box whose matrix
reduces to the identity. Conjugation by `IdTrip.rematch` removes the
node offsets and lets us compose the repairs using bounds on
individual shifts alone. This gives the padded version of the
congruence bridge in §9.
-/

noncomputable section

namespace OAI.NumberTheory.ABC.Effective.Fold

open ABC Decoder Transport
open scoped Pointwise
open Real (log)
open BoxAux Hermite

/-! ## Batching and composition -/

/-! ## The padded list -/

section

variable {p : Params} {L : ℝ} {m ν : ℕ}

variable {P : PacketSys (G p.s ℤ)}
  (hL : p.X ^ 100 ≤ L) (hm : (m : ℝ) ≤ 12 * (p.s : ℝ) ^ 2 / (1 / p.X ^ 80) ^ 2)
  (fit : Fits p.s p.σ.a (1 / p.X ^ 80) p.q m ν)

include hL hm fit

variable (hP : P.Strong p.σ.a p.q)
include hP

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_537 :
    Nat :=
  ec83087_5791_1_436 (nat_lit 1)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_539 :
    Nat :=
  ec83087_5791_1_510 (nat_lit 1)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_545 :
    Nat :=
  ec83087_5791_1_305 ec83087_5791_1_60

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_550 :
    Nat :=
  Nat.add (nat_lit 0) ec83087_5791_1_377

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_556 :
    Nat :=
  ec83087_5791_1_486 (nat_lit 1)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_561 :
    Nat :=
  Nat.add ec83087_5791_1_330 (nat_lit 0)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_578 :
    Nat :=
  ec83087_5791_1_515 (nat_lit 1)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_579 :
    Nat :=
  Nat.add (nat_lit 0) ec83087_5791_1_423

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_583 :
    Nat :=
  ec83087_5791_1_499 (nat_lit 1)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_587 :
    Nat :=
  ec83087_5791_1_529 (nat_lit 1)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_588 :
    Nat :=
  ec83087_5791_1_508 (nat_lit 1)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_591 :
    Nat :=
  Nat.add (nat_lit 0) ec83087_5791_1_315

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_596 :
    Nat :=
  ec83087_5791_1_440 (nat_lit 1)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_617 :
    Nat :=
  Nat.add (nat_lit 0) ec83087_5791_1_339

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_618 :
    Nat :=
  ec83087_5791_1_291 ec83087_5791_1_60

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_620 :
    Nat :=
  Nat.add (nat_lit 0) ec83087_5791_1_357

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_624 :
    Nat :=
  Nat.add (nat_lit 0) ec83087_5791_1_348

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_631 :
    Nat :=
  ec83087_5791_1_454 (nat_lit 1)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_636 :
    Nat :=
  Nat.add (nat_lit 0) ec83087_5791_1_415

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_650 :
    Nat :=
  ec83087_5791_1_452 (nat_lit 1)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_652 :
    Nat :=
  ec83087_5791_1_520 (nat_lit 1)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_665 :
    Nat :=
  ec83087_5791_1_492 (nat_lit 1)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_673 :
    Nat :=
  Nat.add (nat_lit 0) ec83087_5791_1_381

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_674 :
    Nat :=
  ec83087_5791_1_530 (nat_lit 1)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_681 :
    Nat :=
  Nat.add (nat_lit 0) ec83087_5791_1_374

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_690 :
    Nat :=
  Nat.mul (nat_lit 70) ec83087_5791_1_397

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_691 :
    Nat :=
  Nat.add (nat_lit 0) ec83087_5791_1_371

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_692 :
    Nat :=
  Nat.add (nat_lit 0) ec83087_5791_1_356

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_699 :
    Nat :=
  ec83087_5791_1_446 (nat_lit 1)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_700 :
    Nat :=
  Nat.add (nat_lit 0) ec83087_5791_1_390

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_704 :
    Nat :=
  ec83087_5791_1_501 (nat_lit 1)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_757 :
    Nat :=
  ec83087_5791_1_723 (nat_lit 1)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_784 :
    Nat :=
  Nat.mul (nat_lit 5865) ec83087_5791_1_650

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_796 :
    Nat :=
  Nat.add (nat_lit 0) ec83087_5791_1_584

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_804 :
    Nat :=
  ec83087_5791_1_474 ec83087_5791_1_17

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_810 :
    Nat :=
  ec83087_5791_1_527 ec83087_5791_1_67

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_821 :
    Nat :=
  ec83087_5791_1_533 ec83087_5791_1_62

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_841 :
    Nat :=
  ec83087_5791_1_731 (nat_lit 1)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_875 :
    Nat :=
  Nat.mul (nat_lit 100) ec83087_5791_1_545

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_878 :
    Nat :=
  Nat.add ec83087_5791_1_702 (nat_lit 0)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4305 :
    Nat :=
  ec83087_5791_1_117 ec83087_5791_1_4296

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4307 :
    Nat :=
  Nat.add ec83087_5791_1_3668 ec83087_5791_1_3493

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4308 :
    Nat :=
  Nat.add ec83087_5791_1_3458 ec83087_5791_1_3689

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4309 :
    Nat :=
  Nat.add ec83087_5791_1_2842 ec83087_5791_1_3945

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4310 :
    Nat :=
  Nat.add ec83087_5791_1_3062 ec83087_5791_1_3884

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4311 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 98085409592356419987663645644696289603194880) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 98085409592356419987663645644696289603194880) ec83087_5791_1_1127) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 98085409592356419987663645644696289603194880) ec83087_5791_1_1127 (ec83087_5791_1_363 p) (ec83087_5791_1_4232 p m ν ℓ)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4312 :
    Nat :=
  Nat.add ec83087_5791_1_2849 ec83087_5791_1_3949

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4313 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 98085409592356419987663645644701443563950080) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 98085409592356419987663645644701443563950080) ec83087_5791_1_1150) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 98085409592356419987663645644701443563950080) ec83087_5791_1_1150 (ec83087_5791_1_363 p) (ec83087_5791_1_4231 p m ν ℓ)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4314 :
    Nat :=
  Nat.add ec83087_5791_1_3464 ec83087_5791_1_3703

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4315 :
    Nat :=
  Nat.add ec83087_5791_1_3487 ec83087_5791_1_3702

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4316 :
    Nat :=
  Nat.add ec83087_5791_1_3690 ec83087_5791_1_3497

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4317 :
    Nat :=
  Nat.add ec83087_5791_1_3692 ec83087_5791_1_3501

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4318 :
    Nat :=
  Nat.add ec83087_5791_1_3693 ec83087_5791_1_3500

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4319 :
    Nat :=
  ec83087_5791_1_50 ec83087_5791_1_4310

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4320 :
    Nat :=
  ec83087_5791_1_133 ec83087_5791_1_4312

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4321 :
    Nat :=
  ec83087_5791_1_133 ec83087_5791_1_4309

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4322 :
    Nat :=
  ec83087_5791_1_22 ec83087_5791_1_4314

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4323 :
    Nat :=
  Nat.add ec83087_5791_1_3742 ec83087_5791_1_3460

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4324 :
    Nat :=
  Nat.add ec83087_5791_1_3743 ec83087_5791_1_3455

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4325 :
    Nat :=
  Nat.add ec83087_5791_1_2778 ec83087_5791_1_3984

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4326 :
    Nat :=
  Nat.add ec83087_5791_1_3744 ec83087_5791_1_3457

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4327 :
    Nat :=
  ec83087_5791_1_44 ec83087_5791_1_4325

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4328 :
    OAI.NumberTheory.ABC.Effective.Params → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2180764680584627599501775473256350867788480) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2180764680584627599501775473256350867788480) ec83087_5791_1_1219) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2180764680584627599501775473256350867788480) ec83087_5791_1_1219 (ec83087_5791_1_2035 p) (ec83087_5791_1_4049 p m)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4331 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6338253001141147008514342539257448800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6338253001141147008514342539257448800) ec83087_5791_1_1258) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6338253001141147008514342539257448800) ec83087_5791_1_1258 (ec83087_5791_1_1305 p) (ec83087_5791_1_4214 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4333 :
    Nat :=
  Nat.add ec83087_5791_1_3154 ec83087_5791_1_3917

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4336 :
    Nat :=
  ec83087_5791_1_50 ec83087_5791_1_4333

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4338 :
    Nat :=
  Nat.add ec83087_5791_1_2834 ec83087_5791_1_4017

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4339 :
    Nat :=
  Nat.add ec83087_5791_1_2946 ec83087_5791_1_3986

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4340 :
    Nat :=
  Nat.add ec83087_5791_1_3804 ec83087_5791_1_3513

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4341 :
    Nat :=
  Nat.add ec83087_5791_1_2903 ec83087_5791_1_4006

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4342 :
    Nat :=
  Nat.add ec83087_5791_1_2941 ec83087_5791_1_3988

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4343 :
    Nat :=
  ec83087_5791_1_113 ec83087_5791_1_4338

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4344 :
    Nat :=
  ec83087_5791_1_50 ec83087_5791_1_4342

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4345 :
    Nat :=
  ec83087_5791_1_50 ec83087_5791_1_4339

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4346 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 998274847679730653841008949929406270800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 998274847679730653841008949929406270800) ec83087_5791_1_396) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 998274847679730653841008949929406270800) ec83087_5791_1_396 (ec83087_5791_1_1418 p) (ec83087_5791_1_4256 p m ν ℓ t)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4347 :
    Nat :=
  ec83087_5791_1_33 ec83087_5791_1_4341

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4348 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 29948245430391919615230268497876222836) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29948245430391919615230268497876222836) ec83087_5791_1_358) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 29948245430391919615230268497876222836) ec83087_5791_1_358 (ec83087_5791_1_1418 p) (ec83087_5791_1_4263 p m ν ℓ t)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4349 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 998274847679730653841008949929312267600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 998274847679730653841008949929312267600) ec83087_5791_1_412) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 998274847679730653841008949929312267600) ec83087_5791_1_412 (ec83087_5791_1_1418 p) (ec83087_5791_1_4257 p m ν ℓ t)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4350 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 598964908607838392304605369957603083020) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 598964908607838392304605369957603083020) ec83087_5791_1_341) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 598964908607838392304605369957603083020) ec83087_5791_1_341 (ec83087_5791_1_1418 p) (ec83087_5791_1_4262 p m ν ℓ t)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4351 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7986198781437845230728071599434498062400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7986198781437845230728071599434498062400) ec83087_5791_1_367) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7986198781437845230728071599434498062400) ec83087_5791_1_367 (ec83087_5791_1_1418 p) (ec83087_5791_1_4260 p m ν ℓ t)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4352 :
    Nat :=
  Nat.add ec83087_5791_1_3787 ec83087_5791_1_3620

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4354 :
    Nat :=
  Nat.add ec83087_5791_1_3890 ec83087_5791_1_3337

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4355 :
    Nat :=
  ec83087_5791_1_32 ec83087_5791_1_4354

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4357 :
    Nat :=
  Nat.add ec83087_5791_1_3312 ec83087_5791_1_3923

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4358 :
    Nat :=
  Nat.add ec83087_5791_1_3456 ec83087_5791_1_3882

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4359 :
    Nat :=
  Nat.add ec83087_5791_1_3307 ec83087_5791_1_3927

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4360 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 23768448754279301208141808232672993280) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23768448754279301208141808232672993280) ec83087_5791_1_1274) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 23768448754279301208141808232672993280) ec83087_5791_1_1274 (ec83087_5791_1_1305 p) (ec83087_5791_1_4246 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4361 :
    Nat :=
  Nat.add ec83087_5791_1_3462 ec83087_5791_1_3881

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4362 :
    Nat :=
  Nat.add ec83087_5791_1_3459 ec83087_5791_1_3880

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4363 :
    Nat :=
  ec83087_5791_1_22 ec83087_5791_1_4359

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4364 :
    Nat :=
  ec83087_5791_1_50 ec83087_5791_1_4357

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4366 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2180688621548613905737599514169592395304960) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2180688621548613905737599514169592395304960) ec83087_5791_1_1252) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2180688621548613905737599514169592395304960) ec83087_5791_1_1252 (ec83087_5791_1_1383 p) (ec83087_5791_1_4252 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4368 :
    Nat :=
  Nat.add ec83087_5791_1_3378 ec83087_5791_1_3928

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4369 :
    Nat :=
  Nat.add ec83087_5791_1_4155 ec83087_5791_1_2482

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4371 :
    Nat :=
  Nat.add ec83087_5791_1_3628 ec83087_5791_1_3835

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4372 :
    Nat :=
  Nat.add ec83087_5791_1_3327 ec83087_5791_1_3941

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4373 :
    Nat :=
  Nat.add ec83087_5791_1_3637 ec83087_5791_1_3831

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4374 :
    Nat :=
  ec83087_5791_1_20 ec83087_5791_1_4368

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4375 :
    Nat :=
  ec83087_5791_1_22 ec83087_5791_1_4371

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4376 :
    Nat :=
  ec83087_5791_1_22 ec83087_5791_1_4373

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4377 :
    Nat :=
  ec83087_5791_1_0 ec83087_5791_1_4372

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4378 :
    Nat :=
  Nat.add ec83087_5791_1_3210 ec83087_5791_1_3991

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4379 :
    Nat :=
  Nat.add ec83087_5791_1_2879 ec83087_5791_1_4077

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4380 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) ec83087_5791_1_193) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 28) ec83087_5791_1_193 (ec83087_5791_1_2145 p m ν ℓ) (ec83087_5791_1_4226 p m ν ℓ t)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4381 :
    Nat :=
  ec83087_5791_1_32 ec83087_5791_1_4379

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4382 :
    Nat :=
  ec83087_5791_1_32 ec83087_5791_1_4378

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4383 :
    Nat :=
  Nat.add ec83087_5791_1_3857 ec83087_5791_1_3705

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4384 :
    Nat :=
  Nat.add ec83087_5791_1_2985 ec83087_5791_1_4080

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4385 :
    Nat :=
  Nat.add ec83087_5791_1_3505 ec83087_5791_1_3938

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4386 :
    Nat :=
  Nat.add ec83087_5791_1_3512 ec83087_5791_1_3940

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4387 :
    Nat :=
  Nat.add ec83087_5791_1_4012 ec83087_5791_1_3249

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4388 :
    Nat :=
  Nat.add ec83087_5791_1_4018 ec83087_5791_1_3250

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4389 :
    Nat :=
  Nat.add ec83087_5791_1_3785 ec83087_5791_1_3824

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4390 :
    Nat :=
  ec83087_5791_1_50 ec83087_5791_1_4386

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4391 :
    Nat :=
  ec83087_5791_1_50 ec83087_5791_1_4385

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4392 :
    Nat :=
  ec83087_5791_1_22 ec83087_5791_1_4388

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4393 :
    Nat :=
  ec83087_5791_1_50 ec83087_5791_1_4387

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4394 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 1288490188799)) ec83087_5791_1_4384

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4395 :
    Nat :=
  Nat.add ec83087_5791_1_3696 ec83087_5791_1_3888

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4398 :
    Nat :=
  Nat.add ec83087_5791_1_3523 ec83087_5791_1_3952

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4400 :
    Nat :=
  Nat.add ec83087_5791_1_4208 ec83087_5791_1_2716

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4401 :
    Nat :=
  Nat.add ec83087_5791_1_3803 ec83087_5791_1_3837

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4402 :
    OAI.NumberTheory.ABC.Effective.Params → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2180764680584627599501775473256350867788480) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2180764680584627599501775473256350867788480) ec83087_5791_1_1253) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2180764680584627599501775473256350867788480) ec83087_5791_1_1253 (ec83087_5791_1_1382 p) (ec83087_5791_1_4328 p m)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4403 :
    Nat :=
  ec83087_5791_1_22 ec83087_5791_1_4398

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4404 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 29948245430391919615230268497876222836) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29948245430391919615230268497876222836) ec83087_5791_1_630) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 29948245430391919615230268497876222836) ec83087_5791_1_630 (ec83087_5791_1_1316 p) (ec83087_5791_1_4348 p m ν ℓ t)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4405 :
    Nat :=
  Nat.add ec83087_5791_1_3583 ec83087_5791_1_3958

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4406 :
    Nat :=
  Nat.add ec83087_5791_1_3025 ec83087_5791_1_4118

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4407 :
    Nat :=
  ec83087_5791_1_33 ec83087_5791_1_4406

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4408 :
    Nat :=
  Nat.add ec83087_5791_1_3578 ec83087_5791_1_3972

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4409 :
    Nat :=
  Nat.add ec83087_5791_1_3178 ec83087_5791_1_4097

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4410 :
    Nat :=
  Nat.add ec83087_5791_1_3181 ec83087_5791_1_4093

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4411 :
    Nat :=
  Nat.add ec83087_5791_1_4264 ec83087_5791_1_2486

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4412 :
    Nat :=
  Nat.add ec83087_5791_1_3217 ec83087_5791_1_4084

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4413 :
    Nat :=
  Nat.add ec83087_5791_1_3621 ec83087_5791_1_3968

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4416 :
    Nat :=
  ec83087_5791_1_50 ec83087_5791_1_4409

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4417 :
    Nat :=
  ec83087_5791_1_117 ec83087_5791_1_4410

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4418 :
    Nat :=
  Nat.add ec83087_5791_1_3226 ec83087_5791_1_4098

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4419 :
    Nat :=
  Nat.add ec83087_5791_1_3904 ec83087_5791_1_3794

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4420 :
    Nat :=
  ec83087_5791_1_50 ec83087_5791_1_4412

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4421 :
    Nat :=
  Nat.add ec83087_5791_1_3241 ec83087_5791_1_4091

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4422 :
    Nat :=
  Nat.add ec83087_5791_1_4149 ec83087_5791_1_3102

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4423 :
    Nat :=
  Nat.add ec83087_5791_1_4153 ec83087_5791_1_3105

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4424 :
    Nat :=
  Nat.add ec83087_5791_1_4151 ec83087_5791_1_3104

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4425 :
    Nat :=
  Nat.add ec83087_5791_1_3255 ec83087_5791_1_4095

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4426 :
    Nat :=
  ec83087_5791_1_50 ec83087_5791_1_4418

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4427 :
    Nat :=
  ec83087_5791_1_50 ec83087_5791_1_4425

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4428 :
    Nat :=
  ec83087_5791_1_22 ec83087_5791_1_4421

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4429 :
    Nat :=
  Nat.add ec83087_5791_1_3746 ec83087_5791_1_3964

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4430 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 98085409592356419987663645644696289603194880) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 98085409592356419987663645644696289603194880) ec83087_5791_1_1229) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 98085409592356419987663645644696289603194880) ec83087_5791_1_1229 (ec83087_5791_1_2035 p) (ec83087_5791_1_4311 p m ν ℓ)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4431 :
    Nat :=
  Nat.add ec83087_5791_1_3276 ec83087_5791_1_4115

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4432 :
    Nat :=
  Nat.add ec83087_5791_1_3745 ec83087_5791_1_3965

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4434 :
    Nat :=
  Nat.add ec83087_5791_1_3282 ec83087_5791_1_4114

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4435 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 98085409592356419987663645644701443563950080) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 98085409592356419987663645644701443563950080) ec83087_5791_1_1212) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 98085409592356419987663645644701443563950080) ec83087_5791_1_1212 (ec83087_5791_1_2035 p) (ec83087_5791_1_4313 p m ν ℓ)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4436 :
    Nat :=
  Nat.add ec83087_5791_1_4068 ec83087_5791_1_3461

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4437 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 23768448754279301208141808232672993280) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23768448754279301208141808232672993280) ec83087_5791_1_1309) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 23768448754279301208141808232672993280) ec83087_5791_1_1309 (ec83087_5791_1_1383 p) (ec83087_5791_1_4360 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4438 :
    Nat :=
  Nat.add ec83087_5791_1_3853 ec83087_5791_1_3901

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4439 :
    Nat :=
  Nat.add ec83087_5791_1_3855 ec83087_5791_1_3907

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4440 :
    Nat :=
  Nat.add ec83087_5791_1_4024 ec83087_5791_1_3649

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4442 :
    Nat :=
  Nat.add ec83087_5791_1_3515 ec83087_5791_1_4054

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4443 :
    Nat :=
  ec83087_5791_1_50 ec83087_5791_1_4431

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4444 :
    Nat :=
  ec83087_5791_1_22 ec83087_5791_1_4434

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4445 :
    Nat :=
  Nat.add ec83087_5791_1_4019 ec83087_5791_1_3678

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4446 :
    Nat :=
  Nat.add ec83087_5791_1_4292 ec83087_5791_1_2714

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4447 :
    Nat :=
  Nat.add ec83087_5791_1_4122 ec83087_5791_1_3311

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4449 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) ec83087_5791_1_384) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 28) ec83087_5791_1_384 (ec83087_5791_1_1534 p) (ec83087_5791_1_4380 p m ν ℓ t)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4450 :
    Nat :=
  ec83087_5791_1_32 ec83087_5791_1_4447

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4451 :
    Nat :=
  Nat.add ec83087_5791_1_3173 ec83087_5791_1_4195

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4452 :
    OAI.NumberTheory.ABC.Effective.Params → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2180764680584627599501775473256350867788480) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2180764680584627599501775473256350867788480) ec83087_5791_1_1290) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2180764680584627599501775473256350867788480) ec83087_5791_1_1290 ec83087_5791_1_150 (ec83087_5791_1_4402 p m)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4453 :
    Nat :=
  Nat.add ec83087_5791_1_3175 ec83087_5791_1_4194

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4454 :
    Nat :=
  Nat.add ec83087_5791_1_3174 ec83087_5791_1_4196

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4455 :
    Nat :=
  Nat.add ec83087_5791_1_4132 ec83087_5791_1_3364

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4456 :
    Nat :=
  Nat.add ec83087_5791_1_4128 ec83087_5791_1_3374

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4457 :
    Nat :=
  Nat.add ec83087_5791_1_3728 ec83087_5791_1_4016

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4458 :
    Nat :=
  Nat.add ec83087_5791_1_3577 ec83087_5791_1_4059

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4460 :
    Nat :=
  Nat.add ec83087_5791_1_3587 ec83087_5791_1_4062

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4461 :
    OAI.NumberTheory.ABC.Effective.Params → Nat → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6338253001141147008514342539257448800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6338253001141147008514342539257448800) ec83087_5791_1_1298) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6338253001141147008514342539257448800) ec83087_5791_1_1298 (ec83087_5791_1_1889 m t) (ec83087_5791_1_4331 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4462 :
    Nat :=
  Nat.add ec83087_5791_1_3585 ec83087_5791_1_4063

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4463 :
    Nat :=
  Nat.add ec83087_5791_1_3769 ec83087_5791_1_4008

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4464 :
    Nat :=
  ec83087_5791_1_22 ec83087_5791_1_4455

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4465 :
    Nat :=
  ec83087_5791_1_50 ec83087_5791_1_4456

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4467 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7986198781437845230728071599436872923200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7986198781437845230728071599436872923200) ec83087_5791_1_541) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7986198781437845230728071599436872923200) ec83087_5791_1_541 (ec83087_5791_1_3754 p m ν ℓ t) (ec83087_5791_1_3975 p m ν ℓ t)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4468 :
    Nat :=
  Nat.add ec83087_5791_1_3660 ec83087_5791_1_4066

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4471 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 598964908607838392304605369957603083020) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 598964908607838392304605369957603083020) ec83087_5791_1_683) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 598964908607838392304605369957603083020) ec83087_5791_1_683 (ec83087_5791_1_2145 p m ν ℓ) (ec83087_5791_1_4350 p m ν ℓ t)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4476 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 998274847679730653841008949929312267600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 998274847679730653841008949929312267600) ec83087_5791_1_552) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 998274847679730653841008949929312267600) ec83087_5791_1_552 (ec83087_5791_1_2145 p m ν ℓ) (ec83087_5791_1_4349 p m ν ℓ t)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4478 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7986198781437845230728071599434498062400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7986198781437845230728071599434498062400) ec83087_5791_1_553) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7986198781437845230728071599434498062400) ec83087_5791_1_553 (ec83087_5791_1_2145 p m ν ℓ) (ec83087_5791_1_4351 p m ν ℓ t)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4483 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 998274847679730653841008949929406270800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 998274847679730653841008949929406270800) ec83087_5791_1_660) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 998274847679730653841008949929406270800) ec83087_5791_1_660 (ec83087_5791_1_2145 p m ν ℓ) (ec83087_5791_1_4346 p m ν ℓ t)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4484 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 28) ec83087_5791_1_655 (ec83087_5791_1_4449 p m ν ℓ t)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4485 :
    Nat :=
  Nat.add ec83087_5791_1_4173 ec83087_5791_1_3375

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4489 :
    Nat :=
  Nat.add ec83087_5791_1_3625 ec83087_5791_1_4083

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4490 :
    Nat :=
  Nat.add ec83087_5791_1_3950 ec83087_5791_1_3886

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4491 :
    Nat :=
  Nat.add ec83087_5791_1_3823 ec83087_5791_1_3995

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4492 :
    Nat :=
  ec83087_5791_1_32 ec83087_5791_1_4485

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4493 :
    Nat :=
  Nat.add ec83087_5791_1_3985 ec83087_5791_1_3851

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4494 :
    Nat :=
  Nat.add ec83087_5791_1_3623 ec83087_5791_1_4102

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4495 :
    Nat :=
  ec83087_5791_1_22 ec83087_5791_1_4489

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4496 :
    Nat :=
  Nat.add ec83087_5791_1_3516 ec83087_5791_1_4139

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4497 :
    Nat :=
  Nat.add ec83087_5791_1_3279 ec83087_5791_1_4225

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4498 :
    Nat :=
  Nat.add ec83087_5791_1_3284 ec83087_5791_1_4227

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4499 :
    Nat :=
  ec83087_5791_1_50 ec83087_5791_1_4498

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4500 :
    OAI.NumberTheory.ABC.Effective.Params → Nat → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2180688621548613905737599514169592395304960) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2180688621548613905737599514169592395304960) ec83087_5791_1_1287) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2180688621548613905737599514169592395304960) ec83087_5791_1_1287 (ec83087_5791_1_1889 m t) (ec83087_5791_1_4366 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4501 :
    Nat :=
  ec83087_5791_1_50 ec83087_5791_1_4497

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4502 :
    Nat :=
  Nat.add ec83087_5791_1_3999 ec83087_5791_1_3873

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4503 :
    Nat :=
  Nat.add ec83087_5791_1_3874 ec83087_5791_1_4029

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4504 :
    Nat :=
  Nat.add ec83087_5791_1_3957 ec83087_5791_1_3943

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4505 :
    Nat :=
  Nat.add ec83087_5791_1_4258 ec83087_5791_1_3270

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4506 :
    Nat :=
  Nat.add ec83087_5791_1_4178 ec83087_5791_1_3563

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4507 :
    Nat :=
  Nat.add ec83087_5791_1_3996 ec83087_5791_1_3910

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4508 :
    Nat :=
  Nat.add ec83087_5791_1_3997 ec83087_5791_1_3905

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4509 :
    Nat :=
  ec83087_5791_1_22 ec83087_5791_1_4506

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4510 :
    Nat :=
  Nat.add ec83087_5791_1_4133 ec83087_5791_1_3768

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4511 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 98085409592356419987663645644696289603194880) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 98085409592356419987663645644696289603194880) ec83087_5791_1_1272) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 98085409592356419987663645644696289603194880) ec83087_5791_1_1272 (ec83087_5791_1_1382 p) (ec83087_5791_1_4430 p m ν ℓ)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4512 :
    OAI.NumberTheory.ABC.Effective.Params → Nat → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6338253001141147008514342539257448800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6338253001141147008514342539257448800) ec83087_5791_1_1374) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6338253001141147008514342539257448800) ec83087_5791_1_1374 (ec83087_5791_1_724 t) (ec83087_5791_1_4461 p m t)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4513 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 98085409592356419987663645644701443563950080) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 98085409592356419987663645644701443563950080) ec83087_5791_1_1261) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 98085409592356419987663645644701443563950080) ec83087_5791_1_1261 (ec83087_5791_1_1382 p) (ec83087_5791_1_4435 p m ν ℓ)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4514 :
    Nat :=
  Nat.add ec83087_5791_1_3782 ec83087_5791_1_4134

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4515 :
    Nat :=
  Nat.add ec83087_5791_1_3899 ec83087_5791_1_4067

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4516 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 998274847679730653841008949929406270800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 998274847679730653841008949929406270800) ec83087_5791_1_842) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 998274847679730653841008949929406270800) ec83087_5791_1_842 (ec83087_5791_1_1316 p) (ec83087_5791_1_4483 p m ν ℓ t)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4517 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7986198781437845230728071599434498062400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7986198781437845230728071599434498062400) ec83087_5791_1_737) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7986198781437845230728071599434498062400) ec83087_5791_1_737 (ec83087_5791_1_1316 p) (ec83087_5791_1_4478 p m ν ℓ t)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4518 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7986198781437845230728071599436872923200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7986198781437845230728071599436872923200) ec83087_5791_1_873) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7986198781437845230728071599436872923200) ec83087_5791_1_873 (ec83087_5791_1_1381 p) (ec83087_5791_1_4467 p m ν ℓ t)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4519 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 598964908607838392304605369957603083020) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 598964908607838392304605369957603083020) ec83087_5791_1_939) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 598964908607838392304605369957603083020) ec83087_5791_1_939 (ec83087_5791_1_1316 p) (ec83087_5791_1_4471 p m ν ℓ t)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4520 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 29948245430391919615230268497876222836) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29948245430391919615230268497876222836) ec83087_5791_1_893) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 29948245430391919615230268497876222836) ec83087_5791_1_893 (ec83087_5791_1_2145 p m ν ℓ) (ec83087_5791_1_4404 p m ν ℓ t)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4521 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 998274847679730653841008949929312267600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 998274847679730653841008949929312267600) ec83087_5791_1_802) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 998274847679730653841008949929312267600) ec83087_5791_1_802 (ec83087_5791_1_1316 p) (ec83087_5791_1_4476 p m ν ℓ t)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4522 :
    Nat :=
  Nat.add ec83087_5791_1_3514 ec83087_5791_1_4253

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4523 :
    Nat :=
  Nat.add ec83087_5791_1_3801 ec83087_5791_1_4160

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4524 :
    Nat :=
  Nat.add ec83087_5791_1_3482 ec83087_5791_1_4278

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4525 :
    Nat :=
  Nat.add ec83087_5791_1_3496 ec83087_5791_1_4282

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4526 :
    Nat :=
  Nat.add ec83087_5791_1_3704 ec83087_5791_1_4219

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4527 :
    OAI.NumberTheory.ABC.Effective.Params → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2180764680584627599501775473256350867788480) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2180764680584627599501775473256350867788480) ec83087_5791_1_1369) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2180764680584627599501775473256350867788480) ec83087_5791_1_1369 (ec83087_5791_1_1383 p) (ec83087_5791_1_4452 p m)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4528 :
    Nat :=
  Nat.add ec83087_5791_1_3955 ec83087_5791_1_4031

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4529 :
    Nat :=
  ec83087_5791_1_50 ec83087_5791_1_4525

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4530 :
    Nat :=
  ec83087_5791_1_50 ec83087_5791_1_4524

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4531 :
    Nat :=
  Nat.add ec83087_5791_1_3802 ec83087_5791_1_4174

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4532 :
    Nat :=
  Nat.add ec83087_5791_1_3805 ec83087_5791_1_4176

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4533 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 99827484767973065384100894992936468524) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 99827484767973065384100894992936468524) ec83087_5791_1_1101) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 99827484767973065384100894992936468524) ec83087_5791_1_1101 (ec83087_5791_1_3754 p m ν ℓ t) (ec83087_5791_1_4143 p m ν t)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4534 :
    Nat :=
  Nat.add ec83087_5791_1_4040 ec83087_5791_1_3956

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4535 :
    Nat :=
  Nat.add ec83087_5791_1_3538 ec83087_5791_1_4275

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4536 :
    Nat :=
  Nat.add ec83087_5791_1_3542 ec83087_5791_1_4276

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4537 :
    Nat :=
  Nat.add ec83087_5791_1_3509 ec83087_5791_1_4294

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4544 :
    Nat :=
  ec83087_5791_1_50 ec83087_5791_1_4535

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4545 :
    Nat :=
  Nat.add ec83087_5791_1_3213 ec83087_5791_1_4340

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4546 :
    Nat :=
  ec83087_5791_1_50 ec83087_5791_1_4536

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4547 :
    Nat :=
  ec83087_5791_1_22 ec83087_5791_1_4537

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4552 :
    Nat :=
  Nat.add ec83087_5791_1_3564 ec83087_5791_1_4298

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4553 :
    Nat :=
  Nat.add ec83087_5791_1_3994 ec83087_5791_1_4035

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4554 :
    Nat :=
  Nat.add ec83087_5791_1_3936 ec83087_5791_1_4099

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4555 :
    Nat :=
  Nat.add ec83087_5791_1_3937 ec83087_5791_1_4103

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4556 :
    Nat :=
  ec83087_5791_1_22 ec83087_5791_1_4552

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4557 :
    Nat :=
  Nat.add ec83087_5791_1_3909 ec83087_5791_1_4136

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4558 :
    Nat :=
  Nat.add ec83087_5791_1_3903 ec83087_5791_1_4135

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4559 :
    Nat :=
  Nat.add ec83087_5791_1_3607 ec83087_5791_1_4307

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4560 :
    Nat :=
  Nat.add ec83087_5791_1_3779 ec83087_5791_1_4243

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4561 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 98085409592356419987663645644696289603194880) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 98085409592356419987663645644696289603194880) ec83087_5791_1_1300) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 98085409592356419987663645644696289603194880) ec83087_5791_1_1300 ec83087_5791_1_150 (ec83087_5791_1_4511 p m ν ℓ)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4562 :
    Nat :=
  Nat.add ec83087_5791_1_4299 ec83087_5791_1_3627

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4563 :
    Nat :=
  Nat.add ec83087_5791_1_4301 ec83087_5791_1_3631

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4564 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 98085409592356419987663645644701443563950080) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 98085409592356419987663645644701443563950080) ec83087_5791_1_1288) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 98085409592356419987663645644701443563950080) ec83087_5791_1_1288 ec83087_5791_1_150 (ec83087_5791_1_4513 p m ν ℓ)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4566 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7986198781437845230728071599436872923200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7986198781437845230728071599436872923200) ec83087_5791_1_1003) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7986198781437845230728071599436872923200) ec83087_5791_1_1003 (ec83087_5791_1_363 p) (ec83087_5791_1_4518 p m ν ℓ t)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4568 :
    Nat :=
  ec83087_5791_1_22 ec83087_5791_1_4559

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4569 :
    Nat :=
  Nat.add ec83087_5791_1_3645 ec83087_5791_1_4308

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4570 :
    Nat :=
  ec83087_5791_1_22 ec83087_5791_1_4563

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4571 :
    Nat :=
  ec83087_5791_1_22 ec83087_5791_1_4562

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4572 :
    OAI.NumberTheory.ABC.Effective.Params → Nat → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 23768448754279301208141808232672993280) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23768448754279301208141808232672993280) ec83087_5791_1_1368) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 23768448754279301208141808232672993280) ec83087_5791_1_1368 (ec83087_5791_1_1963 m t) (ec83087_5791_1_4437 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4574 :
    Nat :=
  Nat.add ec83087_5791_1_4216 ec83087_5791_1_3865

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4575 :
    Nat :=
  Nat.add ec83087_5791_1_3298 ec83087_5791_1_4358

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4576 :
    Nat :=
  Nat.add ec83087_5791_1_3300 ec83087_5791_1_4362

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4577 :
    Nat :=
  Nat.add ec83087_5791_1_3301 ec83087_5791_1_4361

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4578 :
    Nat :=
  Nat.add ec83087_5791_1_3677 ec83087_5791_1_4316

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4579 :
    Nat :=
  Nat.add ec83087_5791_1_3674 ec83087_5791_1_4317

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4580 :
    Nat :=
  Nat.add ec83087_5791_1_3680 ec83087_5791_1_4318

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4581 :
    Nat :=
  Nat.add ec83087_5791_1_4315 ec83087_5791_1_3687

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4583 :
    Nat :=
  Nat.add ec83087_5791_1_3971 ec83087_5791_1_4125

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4584 :
    Nat :=
  Nat.add ec83087_5791_1_3970 ec83087_5791_1_4126

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4585 :
    Nat :=
  ec83087_5791_1_22 ec83087_5791_1_4581

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4586 :
    Nat :=
  Nat.add ec83087_5791_1_3864 ec83087_5791_1_4244

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4587 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 998274847679730653841008949929312267600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 998274847679730653841008949929312267600) ec83087_5791_1_1074) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 998274847679730653841008949929312267600) ec83087_5791_1_1074 ec83087_5791_1_1289 (ec83087_5791_1_4521 p m ν ℓ t)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4588 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 998274847679730653841008949929406270800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 998274847679730653841008949929406270800) ec83087_5791_1_1011) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 998274847679730653841008949929406270800) ec83087_5791_1_1011 ec83087_5791_1_1289 (ec83087_5791_1_4516 p m ν ℓ t)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4589 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7986198781437845230728071599434498062400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7986198781437845230728071599434498062400) ec83087_5791_1_1071) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7986198781437845230728071599434498062400) ec83087_5791_1_1071 ec83087_5791_1_1289 (ec83087_5791_1_4517 p m ν ℓ t)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4590 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 598964908607838392304605369957603083020) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 598964908607838392304605369957603083020) ec83087_5791_1_1072) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 598964908607838392304605369957603083020) ec83087_5791_1_1072 ec83087_5791_1_1289 (ec83087_5791_1_4519 p m ν ℓ t)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4591 :
    Nat :=
  Nat.add ec83087_5791_1_4070 ec83087_5791_1_4065

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4592 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 29948245430391919615230268497876222836) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29948245430391919615230268497876222836) ec83087_5791_1_983) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 29948245430391919615230268497876222836) ec83087_5791_1_983 (ec83087_5791_1_1417 p) (ec83087_5791_1_4520 p m ν ℓ t)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4593 :
    Nat :=
  Nat.add ec83087_5791_1_4039 ec83087_5791_1_4089

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4594 :
    OAI.NumberTheory.ABC.Effective.Params → Nat → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6338253001141147008514342539257448800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6338253001141147008514342539257448800) ec83087_5791_1_1428) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6338253001141147008514342539257448800) ec83087_5791_1_1428 (ec83087_5791_1_1319 p) (ec83087_5791_1_4512 p m t)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4597 :
    Nat :=
  Nat.add ec83087_5791_1_4050 ec83087_5791_1_4086

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4598 :
    Nat :=
  Nat.add ec83087_5791_1_3357 ec83087_5791_1_4383

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4599 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 99827484767973065384100894992936468524) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 99827484767973065384100894992936468524) ec83087_5791_1_1143) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 99827484767973065384100894992936468524) ec83087_5791_1_1143 (ec83087_5791_1_1315 p) (ec83087_5791_1_4533 p m ν ℓ t)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4600 :
    Nat :=
  Nat.add ec83087_5791_1_4026 ec83087_5791_1_4137

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4601 :
    Nat :=
  Nat.add ec83087_5791_1_3954 ec83087_5791_1_4228

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4602 :
    Nat :=
  Nat.add ec83087_5791_1_4261 ec83087_5791_1_3900

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4603 :
    OAI.NumberTheory.ABC.Effective.Params → Nat → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2180688621548613905737599514169592395304960) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2180688621548613905737599514169592395304960) ec83087_5791_1_1343) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2180688621548613905737599514169592395304960) ec83087_5791_1_1343 (ec83087_5791_1_1963 m t) (ec83087_5791_1_4500 p m t)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4604 :
    Nat :=
  Nat.add ec83087_5791_1_4028 ec83087_5791_1_4157

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4605 :
    Nat :=
  Nat.add ec83087_5791_1_4071 ec83087_5791_1_4105

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4606 :
    Nat :=
  Nat.add ec83087_5791_1_3993 ec83087_5791_1_4200

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4609 :
    OAI.NumberTheory.ABC.Effective.Params → Nat → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 23768448754279301208141808232672993280) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23768448754279301208141808232672993280) ec83087_5791_1_1415) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 23768448754279301208141808232672993280) ec83087_5791_1_1415 ec83087_5791_1_146 (ec83087_5791_1_4572 p m t)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4610 :
    Nat :=
  Nat.add ec83087_5791_1_3713 ec83087_5791_1_4352

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4611 :
    Nat :=
  Nat.add ec83087_5791_1_4020 ec83087_5791_1_4217

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4612 :
    Nat :=
  Nat.add ec83087_5791_1_2920 ec83087_5791_1_4490

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4613 :
    Nat :=
  Nat.add ec83087_5791_1_3478 ec83087_5791_1_4405

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4614 :
    Nat :=
  Nat.add ec83087_5791_1_4355 ec83087_5791_1_3800

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4615 :
    Nat :=
  Nat.add ec83087_5791_1_4190 ec83087_5791_1_4072

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4616 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 98085409592356419987663645644701443563950080) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 98085409592356419987663645644701443563950080) ec83087_5791_1_1364) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 98085409592356419987663645644701443563950080) ec83087_5791_1_1364 (ec83087_5791_1_1383 p) (ec83087_5791_1_4564 p m ν ℓ)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4617 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 98085409592356419987663645644696289603194880) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 98085409592356419987663645644696289603194880) ec83087_5791_1_1334) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 98085409592356419987663645644696289603194880) ec83087_5791_1_1334 (ec83087_5791_1_1383 p) (ec83087_5791_1_4561 p m ν ℓ)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4618 :
    Nat :=
  Nat.add ec83087_5791_1_4322 ec83087_5791_1_3930

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4619 :
    Nat :=
  Nat.add ec83087_5791_1_4009 ec83087_5791_1_4259

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4620 :
    Nat :=
  Nat.add ec83087_5791_1_3695 ec83087_5791_1_4389

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4621 :
    OAI.NumberTheory.ABC.Effective.Params → Nat → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2180764680584627599501775473256350867788480) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2180764680584627599501775473256350867788480) ec83087_5791_1_1426) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2180764680584627599501775473256350867788480) ec83087_5791_1_1426 (ec83087_5791_1_1876 m t) (ec83087_5791_1_4527 p m)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4623 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7986198781437845230728071599434498062400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7986198781437845230728071599434498062400) ec83087_5791_1_1140) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7986198781437845230728071599434498062400) ec83087_5791_1_1140 (ec83087_5791_1_1417 p) (ec83087_5791_1_4589 p m ν ℓ t)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4624 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 998274847679730653841008949929312267600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 998274847679730653841008949929312267600) ec83087_5791_1_1120) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 998274847679730653841008949929312267600) ec83087_5791_1_1120 (ec83087_5791_1_1417 p) (ec83087_5791_1_4587 p m ν ℓ t)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4625 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 598964908607838392304605369957603083020) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 598964908607838392304605369957603083020) ec83087_5791_1_1134) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 598964908607838392304605369957603083020) ec83087_5791_1_1134 (ec83087_5791_1_1417 p) (ec83087_5791_1_4590 p m ν ℓ t)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4626 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 998274847679730653841008949929406270800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 998274847679730653841008949929406270800) ec83087_5791_1_1156) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 998274847679730653841008949929406270800) ec83087_5791_1_1156 (ec83087_5791_1_1417 p) (ec83087_5791_1_4588 p m ν ℓ t)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4627 :
    OAI.NumberTheory.ABC.Effective.Params → Nat → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2180688621548613905737599514169592395304960) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2180688621548613905737599514169592395304960) ec83087_5791_1_1407) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2180688621548613905737599514169592395304960) ec83087_5791_1_1407 ec83087_5791_1_146 (ec83087_5791_1_4603 p m t)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4629 :
    Nat :=
  Nat.add ec83087_5791_1_3797 ec83087_5791_1_4382

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4630 :
    Nat :=
  Nat.add ec83087_5791_1_4127 ec83087_5791_1_4201

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4631 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 99827484767973065384100894992936468524) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 99827484767973065384100894992936468524) ec83087_5791_1_1225) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 99827484767973065384100894992936468524) ec83087_5791_1_1225 (ec83087_5791_1_1304 p) (ec83087_5791_1_4599 p m ν ℓ t)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4632 :
    OAI.NumberTheory.ABC.Effective.Params → Nat → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 23768448754279301208141808232672993280) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23768448754279301208141808232672993280) ec83087_5791_1_1454) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 23768448754279301208141808232672993280) ec83087_5791_1_1454 ec83087_5791_1_142 (ec83087_5791_1_4609 p m t)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4633 :
    OAI.NumberTheory.ABC.Effective.Params → Nat → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6338253001141147008514342539257448800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6338253001141147008514342539257448800) ec83087_5791_1_1450) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6338253001141147008514342539257448800) ec83087_5791_1_1450 (ec83087_5791_1_1250 p) (ec83087_5791_1_4594 p m t)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4634 :
    Nat :=
  Nat.add ec83087_5791_1_3676 ec83087_5791_1_4424

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4635 :
    Nat :=
  Nat.add ec83087_5791_1_3681 ec83087_5791_1_4422

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4636 :
    Nat :=
  Nat.add ec83087_5791_1_3675 ec83087_5791_1_4423

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4640 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 98085409592356419987663645644696289603194880) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 98085409592356419987663645644696289603194880) ec83087_5791_1_1424) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 98085409592356419987663645644696289603194880) ec83087_5791_1_1424 ec83087_5791_1_146 (ec83087_5791_1_4617 p m ν ℓ)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4641 :
    Nat :=
  Nat.add ec83087_5791_1_4041 ec83087_5791_1_4319

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4642 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 98085409592356419987663645644701443563950080) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 98085409592356419987663645644701443563950080) ec83087_5791_1_1412) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 98085409592356419987663645644701443563950080) ec83087_5791_1_1412 ec83087_5791_1_146 (ec83087_5791_1_4616 p m ν ℓ)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4643 :
    Nat :=
  Nat.add ec83087_5791_1_4185 ec83087_5791_1_4241

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4644 :
    OAI.NumberTheory.ABC.Effective.Params → Nat → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2180688621548613905737599514169592395304960) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2180688621548613905737599514169592395304960) ec83087_5791_1_1446) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2180688621548613905737599514169592395304960) ec83087_5791_1_1446 ec83087_5791_1_142 (ec83087_5791_1_4627 p m t)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4645 :
    Nat :=
  Nat.add ec83087_5791_1_4158 ec83087_5791_1_4286

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4646 :
    Nat :=
  Nat.add ec83087_5791_1_4159 ec83087_5791_1_4284

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4648 :
    Nat :=
  Nat.add ec83087_5791_1_4417 ec83087_5791_1_3850

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4649 :
    Nat :=
  Nat.add ec83087_5791_1_4416 ec83087_5791_1_3856

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4650 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 998274847679730653841008949929406270800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 998274847679730653841008949929406270800) ec83087_5791_1_1209) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 998274847679730653841008949929406270800) ec83087_5791_1_1209 (ec83087_5791_1_1315 p) (ec83087_5791_1_4626 p m ν ℓ t)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4651 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 998274847679730653841008949929312267600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 998274847679730653841008949929312267600) ec83087_5791_1_1214) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 998274847679730653841008949929312267600) ec83087_5791_1_1214 (ec83087_5791_1_1315 p) (ec83087_5791_1_4624 p m ν ℓ t)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4652 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7986198781437845230728071599434498062400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7986198781437845230728071599434498062400) ec83087_5791_1_1203) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7986198781437845230728071599434498062400) ec83087_5791_1_1203 (ec83087_5791_1_1315 p) (ec83087_5791_1_4623 p m ν ℓ t)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4653 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 598964908607838392304605369957603083020) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 598964908607838392304605369957603083020) ec83087_5791_1_1231) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 598964908607838392304605369957603083020) ec83087_5791_1_1231 (ec83087_5791_1_1315 p) (ec83087_5791_1_4625 p m ν ℓ t)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4658 :
    OAI.NumberTheory.ABC.Effective.Params → Nat → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6338253001141147008514342539257448800) ec83087_5791_1_1506 (ec83087_5791_1_4633 p m t)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4661 :
    Nat :=
  Nat.add ec83087_5791_1_4203 ec83087_5791_1_4285

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4666 :
    Nat :=
  Nat.add ec83087_5791_1_4189 ec83087_5791_1_4291

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4669 :
    Nat :=
  Nat.add ec83087_5791_1_4374 ec83087_5791_1_4027

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4670 :
    Nat :=
  Nat.add ec83087_5791_1_4215 ec83087_5791_1_4283

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4671 :
    Nat :=
  Nat.add ec83087_5791_1_4218 ec83087_5791_1_4287

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4675 :
    Nat :=
  Nat.add ec83087_5791_1_4209 ec83087_5791_1_4305

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4676 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 99827484767973065384100894992936468524) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 99827484767973065384100894992936468524) ec83087_5791_1_1265) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 99827484767973065384100894992936468524) ec83087_5791_1_1265 (ec83087_5791_1_1381 p) (ec83087_5791_1_4631 p m ν ℓ t)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4677 :
    Nat :=
  Nat.add ec83087_5791_1_4210 ec83087_5791_1_4304

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4678 :
    Nat :=
  Nat.add ec83087_5791_1_3878 ec83087_5791_1_4442

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4680 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 98085409592356419987663645644701443563950080) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 98085409592356419987663645644701443563950080) ec83087_5791_1_1456) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 98085409592356419987663645644701443563950080) ec83087_5791_1_1456 ec83087_5791_1_142 (ec83087_5791_1_4642 p m ν ℓ)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4681 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 98085409592356419987663645644696289603194880) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 98085409592356419987663645644696289603194880) ec83087_5791_1_1444) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 98085409592356419987663645644696289603194880) ec83087_5791_1_1444 ec83087_5791_1_142 (ec83087_5791_1_4640 p m ν ℓ)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4682 :
    Nat :=
  Nat.add ec83087_5791_1_4255 ec83087_5791_1_4245

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4683 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7986198781437845230728071599436872923200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7986198781437845230728071599436872923200) ec83087_5791_1_1173) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7986198781437845230728071599436872923200) ec83087_5791_1_1173 (ec83087_5791_1_2925 m ν t) (ec83087_5791_1_4566 p m ν ℓ t)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4685 :
    OAI.NumberTheory.ABC.Effective.Params → Nat → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 23768448754279301208141808232672993280) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23768448754279301208141808232672993280) ec83087_5791_1_1496) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 23768448754279301208141808232672993280) ec83087_5791_1_1496 (ec83087_5791_1_1301 p) (ec83087_5791_1_4632 p m t)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4686 :
    Nat :=
  Nat.add ec83087_5791_1_3920 ec83087_5791_1_4454

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4687 :
    Nat :=
  Nat.add ec83087_5791_1_3914 ec83087_5791_1_4451

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4688 :
    Nat :=
  Nat.add ec83087_5791_1_3916 ec83087_5791_1_4453

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4689 :
    Nat :=
  Nat.add ec83087_5791_1_4222 ec83087_5791_1_4327

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4690 :
    Nat :=
  Nat.add ec83087_5791_1_3783 ec83087_5791_1_4505

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4691 :
    Nat :=
  Nat.add ec83087_5791_1_4377 ec83087_5791_1_4112

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4692 :
    OAI.NumberTheory.ABC.Effective.Params → Nat → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2180764680584627599501775473256350867788480) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2180764680584627599501775473256350867788480) ec83087_5791_1_1463) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2180764680584627599501775473256350867788480) ec83087_5791_1_1463 (ec83087_5791_1_1889 m t) (ec83087_5791_1_4621 p m t)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4693 :
    Nat :=
  Nat.add ec83087_5791_1_4266 ec83087_5791_1_4320

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4694 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 99827484767973065384100894992936468524) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 99827484767973065384100894992936468524) ec83087_5791_1_1293) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 99827484767973065384100894992936468524) ec83087_5791_1_1293 (ec83087_5791_1_157 p) (ec83087_5791_1_4676 p m ν ℓ t)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4695 :
    Nat :=
  Nat.add ec83087_5791_1_4281 ec83087_5791_1_4321

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4696 :
    Nat :=
  Nat.add ec83087_5791_1_4048 ec83087_5791_1_4407

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4706 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 998274847679730653841008949929406270800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 998274847679730653841008949929406270800) ec83087_5791_1_1276) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 998274847679730653841008949929406270800) ec83087_5791_1_1276 (ec83087_5791_1_1381 p) (ec83087_5791_1_4650 p m ν ℓ t)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4707 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 998274847679730653841008949929312267600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 998274847679730653841008949929312267600) ec83087_5791_1_1254) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 998274847679730653841008949929312267600) ec83087_5791_1_1254 (ec83087_5791_1_1381 p) (ec83087_5791_1_4651 p m ν ℓ t)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4708 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7986198781437845230728071599434498062400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7986198781437845230728071599434498062400) ec83087_5791_1_1275) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7986198781437845230728071599434498062400) ec83087_5791_1_1275 (ec83087_5791_1_1381 p) (ec83087_5791_1_4652 p m ν ℓ t)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4709 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 598964908607838392304605369957603083020) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 598964908607838392304605369957603083020) ec83087_5791_1_1241) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 598964908607838392304605369957603083020) ec83087_5791_1_1241 (ec83087_5791_1_1381 p) (ec83087_5791_1_4653 p m ν ℓ t)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4710 :
    OAI.NumberTheory.ABC.Effective.Params → Nat → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2180688621548613905737599514169592395304960) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2180688621548613905737599514169592395304960) ec83087_5791_1_1500) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2180688621548613905737599514169592395304960) ec83087_5791_1_1500 (ec83087_5791_1_1301 p) (ec83087_5791_1_4644 p m t)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4711 :
    Nat :=
  Nat.add ec83087_5791_1_4202 ec83087_5791_1_4376

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4712 :
    Nat :=
  Nat.add ec83087_5791_1_4060 ec83087_5791_1_4428

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4713 :
    Nat :=
  Nat.add ec83087_5791_1_4021 ec83087_5791_1_4462

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4714 :
    Nat :=
  Nat.add ec83087_5791_1_4022 ec83087_5791_1_4458

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4715 :
    Nat :=
  Nat.add ec83087_5791_1_4023 ec83087_5791_1_4460

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4716 :
    Nat :=
  Nat.add ec83087_5791_1_4175 ec83087_5791_1_4394

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4717 :
    Nat :=
  Nat.add ec83087_5791_1_4393 ec83087_5791_1_4177

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4721 :
    Nat :=
  Nat.add ec83087_5791_1_4242 ec83087_5791_1_4375

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4722 :
    Nat :=
  Nat.add ec83087_5791_1_3652 ec83087_5791_1_4586

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4723 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 98085409592356419987663645644696289603194880) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 98085409592356419987663645644696289603194880) ec83087_5791_1_1510) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 98085409592356419987663645644696289603194880) ec83087_5791_1_1510 (ec83087_5791_1_1301 p) (ec83087_5791_1_4681 p m ν ℓ)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4724 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 98085409592356419987663645644701443563950080) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 98085409592356419987663645644701443563950080) ec83087_5791_1_1497) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 98085409592356419987663645644701443563950080) ec83087_5791_1_1497 (ec83087_5791_1_1301 p) (ec83087_5791_1_4680 p m ν ℓ)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4725 :
    OAI.NumberTheory.ABC.Effective.Params → Nat → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2180764680584627599501775473256350867788480) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2180764680584627599501775473256350867788480) ec83087_5791_1_1507) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2180764680584627599501775473256350867788480) ec83087_5791_1_1507 (ec83087_5791_1_144 m) (ec83087_5791_1_4692 p m t)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4726 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 99827484767973065384100894992936468524) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 99827484767973065384100894992936468524) ec83087_5791_1_1335) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 99827484767973065384100894992936468524) ec83087_5791_1_1335 (ec83087_5791_1_363 p) (ec83087_5791_1_4694 p m ν ℓ t)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4727 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7986198781437845230728071599436872923200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7986198781437845230728071599436872923200) ec83087_5791_1_1202) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7986198781437845230728071599436872923200) ec83087_5791_1_1202 (ec83087_5791_1_1826 m ν) (ec83087_5791_1_4683 p m ν ℓ t)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4728 :
    OAI.NumberTheory.ABC.Effective.Params → Nat → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 23768448754279301208141808232672993280) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23768448754279301208141808232672993280) ec83087_5791_1_1558) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 23768448754279301208141808232672993280) ec83087_5791_1_1558 (ec83087_5791_1_1418 p) (ec83087_5791_1_4685 p m t)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4729 :
    Nat :=
  Nat.add ec83087_5791_1_4087 ec83087_5791_1_4492

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4730 :
    Nat :=
  Nat.add ec83087_5791_1_4343 ec83087_5791_1_4347

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4731 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 998274847679730653841008949929312267600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 998274847679730653841008949929312267600) ec83087_5791_1_1286) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 998274847679730653841008949929312267600) ec83087_5791_1_1286 (ec83087_5791_1_1304 p) (ec83087_5791_1_4707 p m ν ℓ t)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4732 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 598964908607838392304605369957603083020) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 598964908607838392304605369957603083020) ec83087_5791_1_1306) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 598964908607838392304605369957603083020) ec83087_5791_1_1306 (ec83087_5791_1_1304 p) (ec83087_5791_1_4709 p m ν ℓ t)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4733 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 998274847679730653841008949929406270800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 998274847679730653841008949929406270800) ec83087_5791_1_1292) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 998274847679730653841008949929406270800) ec83087_5791_1_1292 (ec83087_5791_1_1304 p) (ec83087_5791_1_4706 p m ν ℓ t)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4734 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7986198781437845230728071599434498062400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7986198781437845230728071599434498062400) ec83087_5791_1_1307) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7986198781437845230728071599434498062400) ec83087_5791_1_1307 (ec83087_5791_1_1304 p) (ec83087_5791_1_4708 p m ν ℓ t)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4735 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 29948245430391919615230268497876222836) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29948245430391919615230268497876222836) ec83087_5791_1_1147) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 29948245430391919615230268497876222836) ec83087_5791_1_1147 (ec83087_5791_1_3754 p m ν ℓ t) (ec83087_5791_1_4592 p m ν ℓ t)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4736 :
    Nat :=
  Nat.add ec83087_5791_1_4213 ec83087_5791_1_4457

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4737 :
    Nat :=
  Nat.add ec83087_5791_1_4547 ec83087_5791_1_3998

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4742 :
    OAI.NumberTheory.ABC.Effective.Params → Nat → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2180688621548613905737599514169592395304960) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2180688621548613905737599514169592395304960) ec83087_5791_1_1562) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2180688621548613905737599514169592395304960) ec83087_5791_1_1562 (ec83087_5791_1_1418 p) (ec83087_5791_1_4710 p m t)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4745 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 99827484767973065384100894992936468524) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 99827484767973065384100894992936468524) ec83087_5791_1_1425) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 99827484767973065384100894992936468524) ec83087_5791_1_1425 (ec83087_5791_1_1299 p) (ec83087_5791_1_4726 p m ν ℓ t)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4746 :
    Nat :=
  Nat.add ec83087_5791_1_4108 ec83087_5791_1_4522

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4747 :
    OAI.NumberTheory.ABC.Effective.Params → Nat → Nat → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 23768448754279301208141808232672993280) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23768448754279301208141808232672993280) ec83087_5791_1_1588) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 23768448754279301208141808232672993280) ec83087_5791_1_1588 (ec83087_5791_1_289 ν) (ec83087_5791_1_4728 p m t)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4748 :
    Nat :=
  Nat.add ec83087_5791_1_3877 ec83087_5791_1_4611

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4749 :
    Nat :=
  Nat.add ec83087_5791_1_4073 ec83087_5791_1_4545

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4750 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7986198781437845230728071599434498062400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7986198781437845230728071599434498062400) ec83087_5791_1_1331) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7986198781437845230728071599434498062400) ec83087_5791_1_1331 (ec83087_5791_1_363 p) (ec83087_5791_1_4734 p m ν ℓ t)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4751 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 998274847679730653841008949929312267600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 998274847679730653841008949929312267600) ec83087_5791_1_1340) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 998274847679730653841008949929312267600) ec83087_5791_1_1340 (ec83087_5791_1_363 p) (ec83087_5791_1_4731 p m ν ℓ t)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4752 :
    Nat :=
  Nat.add ec83087_5791_1_4363 ec83087_5791_1_4392

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4753 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 598964908607838392304605369957603083020) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 598964908607838392304605369957603083020) ec83087_5791_1_1353) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 598964908607838392304605369957603083020) ec83087_5791_1_1353 (ec83087_5791_1_363 p) (ec83087_5791_1_4732 p m ν ℓ t)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4754 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 998274847679730653841008949929406270800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 998274847679730653841008949929406270800) ec83087_5791_1_1354) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 998274847679730653841008949929406270800) ec83087_5791_1_1354 (ec83087_5791_1_363 p) (ec83087_5791_1_4733 p m ν ℓ t)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4757 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 98085409592356419987663645644701443563950080) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 98085409592356419987663645644701443563950080) ec83087_5791_1_1566) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 98085409592356419987663645644701443563950080) ec83087_5791_1_1566 (ec83087_5791_1_1418 p) (ec83087_5791_1_4724 p m ν ℓ)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4758 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 98085409592356419987663645644696289603194880) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 98085409592356419987663645644696289603194880) ec83087_5791_1_1547) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 98085409592356419987663645644696289603194880) ec83087_5791_1_1547 (ec83087_5791_1_1418 p) (ec83087_5791_1_4723 p m ν ℓ)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4759 :
    Nat :=
  Nat.add ec83087_5791_1_4369 ec83087_5791_1_4408

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4760 :
    Nat :=
  Nat.add ec83087_5791_1_3969 ec83087_5791_1_4606

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4761 :
    Nat :=
  Nat.add ec83087_5791_1_4104 ec83087_5791_1_4560

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4762 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 29948245430391919615230268497876222836) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29948245430391919615230268497876222836) ec83087_5791_1_1228) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 29948245430391919615230268497876222836) ec83087_5791_1_1228 (ec83087_5791_1_1315 p) (ec83087_5791_1_4735 p m ν ℓ t)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4763 :
    Nat :=
  Nat.add ec83087_5791_1_4499 ec83087_5791_1_4302

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4764 :
    Nat :=
  Nat.add ec83087_5791_1_4501 ec83087_5791_1_4303

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4765 :
    Nat :=
  Nat.add ec83087_5791_1_4212 ec83087_5791_1_4523

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4766 :
    Nat :=
  Nat.add ec83087_5791_1_4427 ec83087_5791_1_4364

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4767 :
    OAI.NumberTheory.ABC.Effective.Params → Nat → Nat → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2180688621548613905737599514169592395304960) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2180688621548613905737599514169592395304960) ec83087_5791_1_1602) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2180688621548613905737599514169592395304960) ec83087_5791_1_1602 (ec83087_5791_1_289 ν) (ec83087_5791_1_4742 p m t)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4768 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7986198781437845230728071599436872923200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7986198781437845230728071599436872923200) ec83087_5791_1_1249) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7986198781437845230728071599436872923200) ec83087_5791_1_1249 (ec83087_5791_1_1963 m t) (ec83087_5791_1_4727 p m ν ℓ t)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4769 :
    OAI.NumberTheory.ABC.Effective.Params → Nat → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2180764680584627599501775473256350867788480) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2180764680584627599501775473256350867788480) ec83087_5791_1_1551) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2180764680584627599501775473256350867788480) ec83087_5791_1_1551 (ec83087_5791_1_1963 m t) (ec83087_5791_1_4725 p m t)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4770 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 99827484767973065384100894992936468524) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 99827484767973065384100894992936468524) ec83087_5791_1_1473) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 99827484767973065384100894992936468524) ec83087_5791_1_1473 (ec83087_5791_1_152 p) (ec83087_5791_1_4745 p m ν ℓ t)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4771 :
    Nat :=
  Nat.add ec83087_5791_1_3911 ec83087_5791_1_4630

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4772 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 998274847679730653841008949929406270800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 998274847679730653841008949929406270800) ec83087_5791_1_1393) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 998274847679730653841008949929406270800) ec83087_5791_1_1393 (ec83087_5791_1_157 p) (ec83087_5791_1_4754 p m ν ℓ t)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4773 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 598964908607838392304605369957603083020) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 598964908607838392304605369957603083020) ec83087_5791_1_1398) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 598964908607838392304605369957603083020) ec83087_5791_1_1398 (ec83087_5791_1_157 p) (ec83087_5791_1_4753 p m ν ℓ t)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4774 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7986198781437845230728071599434498062400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7986198781437845230728071599434498062400) ec83087_5791_1_1414) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7986198781437845230728071599434498062400) ec83087_5791_1_1414 (ec83087_5791_1_157 p) (ec83087_5791_1_4750 p m ν ℓ t)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4775 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 998274847679730653841008949929312267600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 998274847679730653841008949929312267600) ec83087_5791_1_1410) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 998274847679730653841008949929312267600) ec83087_5791_1_1410 (ec83087_5791_1_157 p) (ec83087_5791_1_4751 p m ν ℓ t)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4776 :
    Nat :=
  Nat.add ec83087_5791_1_4229 ec83087_5791_1_4544

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4777 :
    Nat :=
  Nat.add ec83087_5791_1_4230 ec83087_5791_1_4546

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4778 :
    Nat :=
  Nat.add ec83087_5791_1_4450 ec83087_5791_1_4381

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4779 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 98085409592356419987663645644701443563950080) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 98085409592356419987663645644701443563950080) ec83087_5791_1_1600) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 98085409592356419987663645644701443563950080) ec83087_5791_1_1600 (ec83087_5791_1_289 ν) (ec83087_5791_1_4757 p m ν ℓ)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4780 :
    Nat :=
  Nat.add ec83087_5791_1_4411 ec83087_5791_1_4413

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4783 :
    Nat :=
  Nat.add ec83087_5791_1_4162 ec83087_5791_1_4598

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4784 :
    Nat :=
  Nat.add ec83087_5791_1_4344 ec83087_5791_1_4507

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4785 :
    Nat :=
  Nat.add ec83087_5791_1_4345 ec83087_5791_1_4508

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4786 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7986198781437845230728071599436872923200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7986198781437845230728071599436872923200) ec83087_5791_1_1302) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7986198781437845230728071599436872923200) ec83087_5791_1_1302 ec83087_5791_1_146 (ec83087_5791_1_4768 p m ν ℓ t)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4787 :
    Nat :=
  Nat.add ec83087_5791_1_4234 ec83087_5791_1_4579

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4788 :
    Nat :=
  Nat.add ec83087_5791_1_4235 ec83087_5791_1_4578

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4789 :
    Nat :=
  Nat.add ec83087_5791_1_4236 ec83087_5791_1_4580

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4790 :
    OAI.NumberTheory.ABC.Effective.Params → Nat → Nat → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 23768448754279301208141808232672993280) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23768448754279301208141808232672993280) ec83087_5791_1_1636) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 23768448754279301208141808232672993280) ec83087_5791_1_1636 (ec83087_5791_1_1316 p) (ec83087_5791_1_4747 p m ν t)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4791 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 98085409592356419987663645644696289603194880) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 98085409592356419987663645644696289603194880) ec83087_5791_1_1594) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 98085409592356419987663645644696289603194880) ec83087_5791_1_1594 (ec83087_5791_1_1316 p) (ec83087_5791_1_4758 p m ν ℓ)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4799 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 29948245430391919615230268497876222836) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29948245430391919615230268497876222836) ec83087_5791_1_1266) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 29948245430391919615230268497876222836) ec83087_5791_1_1266 (ec83087_5791_1_1381 p) (ec83087_5791_1_4762 p m ν ℓ t)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4800 :
    Nat :=
  Nat.add ec83087_5791_1_3942 ec83087_5791_1_4643

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4801 :
    Nat :=
  Nat.add ec83087_5791_1_4300 ec83087_5791_1_4569

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4803 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 99827484767973065384100894992936468524) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 99827484767973065384100894992936468524) ec83087_5791_1_1508) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 99827484767973065384100894992936468524) ec83087_5791_1_1508 (ec83087_5791_1_362 p) (ec83087_5791_1_4770 p m ν ℓ t)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4804 :
    Nat :=
  Nat.add ec83087_5791_1_4440 ec83087_5791_1_4429

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4805 :
    OAI.NumberTheory.ABC.Effective.Params → Nat → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2180764680584627599501775473256350867788480) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2180764680584627599501775473256350867788480) ec83087_5791_1_1584) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2180764680584627599501775473256350867788480) ec83087_5791_1_1584 (ec83087_5791_1_457 t) (ec83087_5791_1_4769 p m t)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4806 :
    Nat :=
  Nat.add ec83087_5791_1_4445 ec83087_5791_1_4432

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4807 :
    Nat :=
  Nat.add ec83087_5791_1_3935 ec83087_5791_1_4666

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4808 :
    Nat :=
  Nat.add ec83087_5791_1_4326 ec83087_5791_1_4575

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4809 :
    Nat :=
  Nat.add ec83087_5791_1_4324 ec83087_5791_1_4577

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4810 :
    Nat :=
  Nat.add ec83087_5791_1_4323 ec83087_5791_1_4576

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4811 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 598964908607838392304605369957603083020) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 598964908607838392304605369957603083020) ec83087_5791_1_1455) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 598964908607838392304605369957603083020) ec83087_5791_1_1455 (ec83087_5791_1_1299 p) (ec83087_5791_1_4773 p m ν ℓ t)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4812 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7986198781437845230728071599434498062400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7986198781437845230728071599434498062400) ec83087_5791_1_1464) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7986198781437845230728071599434498062400) ec83087_5791_1_1464 (ec83087_5791_1_1299 p) (ec83087_5791_1_4774 p m ν ℓ t)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4813 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 998274847679730653841008949929406270800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 998274847679730653841008949929406270800) ec83087_5791_1_1477) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 998274847679730653841008949929406270800) ec83087_5791_1_1477 (ec83087_5791_1_1299 p) (ec83087_5791_1_4772 p m ν ℓ t)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4814 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 998274847679730653841008949929312267600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 998274847679730653841008949929312267600) ec83087_5791_1_1448) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 998274847679730653841008949929312267600) ec83087_5791_1_1448 (ec83087_5791_1_1299 p) (ec83087_5791_1_4775 p m ν ℓ t)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4815 :
    OAI.NumberTheory.ABC.Effective.Params → Nat → Nat → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2180688621548613905737599514169592395304960) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2180688621548613905737599514169592395304960) ec83087_5791_1_1639) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2180688621548613905737599514169592395304960) ec83087_5791_1_1639 (ec83087_5791_1_1316 p) (ec83087_5791_1_4767 p m ν t)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4816 :
    Nat :=
  Nat.add ec83087_5791_1_4444 ec83087_5791_1_4464

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4817 :
    Nat :=
  Nat.add ec83087_5791_1_4443 ec83087_5791_1_4465

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4818 :
    Nat :=
  Nat.add ec83087_5791_1_4274 ec83087_5791_1_4601

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4819 :
    Nat :=
  Nat.add ec83087_5791_1_4395 ec83087_5791_1_4526

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4820 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 98085409592356419987663645644696289603194880) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 98085409592356419987663645644696289603194880) ec83087_5791_1_1619) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 98085409592356419987663645644696289603194880) ec83087_5791_1_1619 (ec83087_5791_1_289 ν) (ec83087_5791_1_4791 p m ν ℓ)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4821 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 98085409592356419987663645644701443563950080) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 98085409592356419987663645644701443563950080) ec83087_5791_1_1624) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 98085409592356419987663645644701443563950080) ec83087_5791_1_1624 (ec83087_5791_1_1316 p) (ec83087_5791_1_4779 p m ν ℓ)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4823 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 29948245430391919615230268497876222836) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29948245430391919615230268497876222836) ec83087_5791_1_1297) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 29948245430391919615230268497876222836) ec83087_5791_1_1297 (ec83087_5791_1_1304 p) (ec83087_5791_1_4799 p m ν ℓ t)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4824 :
    Nat :=
  Nat.add ec83087_5791_1_4400 ec83087_5791_1_4531

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4825 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7986198781437845230728071599436872923200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7986198781437845230728071599436872923200) ec83087_5791_1_1350) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7986198781437845230728071599436872923200) ec83087_5791_1_1350 (ec83087_5791_1_1534 p) (ec83087_5791_1_4786 p m ν ℓ t)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4826 :
    Nat :=
  Nat.add ec83087_5791_1_4110 ec83087_5791_1_4645

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4827 :
    Nat :=
  Nat.add ec83087_5791_1_4109 ec83087_5791_1_4646

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4828 :
    OAI.NumberTheory.ABC.Effective.Params → Nat → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2180764680584627599501775473256350867788480) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2180764680584627599501775473256350867788480) ec83087_5791_1_1642) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2180764680584627599501775473256350867788480) ec83087_5791_1_1642 ec83087_5791_1_146 (ec83087_5791_1_4805 p m t)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4829 :
    Nat :=
  Nat.add ec83087_5791_1_4494 ec83087_5791_1_4496

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4830 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 598964908607838392304605369957603083020) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 598964908607838392304605369957603083020) ec83087_5791_1_1512) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 598964908607838392304605369957603083020) ec83087_5791_1_1512 (ec83087_5791_1_152 p) (ec83087_5791_1_4811 p m ν ℓ t)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4831 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 998274847679730653841008949929406270800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 998274847679730653841008949929406270800) ec83087_5791_1_1516) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 998274847679730653841008949929406270800) ec83087_5791_1_1516 (ec83087_5791_1_152 p) (ec83087_5791_1_4813 p m ν ℓ t)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4832 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7986198781437845230728071599434498062400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7986198781437845230728071599434498062400) ec83087_5791_1_1514) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7986198781437845230728071599434498062400) ec83087_5791_1_1514 (ec83087_5791_1_152 p) (ec83087_5791_1_4812 p m ν ℓ t)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4833 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 998274847679730653841008949929312267600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 998274847679730653841008949929312267600) ec83087_5791_1_1520) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 998274847679730653841008949929312267600) ec83087_5791_1_1520 (ec83087_5791_1_152 p) (ec83087_5791_1_4814 p m ν ℓ t)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4835 :
    OAI.NumberTheory.ABC.Effective.Params → Nat → Nat → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 23768448754279301208141808232672993280) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23768448754279301208141808232672993280) ec83087_5791_1_1682) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 23768448754279301208141808232672993280) ec83087_5791_1_1682 (ec83087_5791_1_1417 p) (ec83087_5791_1_4790 p m ν t)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4836 :
    Nat :=
  Nat.add ec83087_5791_1_4491 ec83087_5791_1_4503

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4837 :
    Nat :=
  Nat.add ec83087_5791_1_4446 ec83087_5791_1_4532

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4838 :
    Nat :=
  Nat.add ec83087_5791_1_4169 ec83087_5791_1_4670

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4839 :
    Nat :=
  Nat.add ec83087_5791_1_4168 ec83087_5791_1_4671

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4844 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 29948245430391919615230268497876222836) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29948245430391919615230268497876222836) ec83087_5791_1_1358) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 29948245430391919615230268497876222836) ec83087_5791_1_1358 (ec83087_5791_1_363 p) (ec83087_5791_1_4823 p m ν ℓ t)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4845 :
    OAI.NumberTheory.ABC.Effective.Params → Nat → Nat → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2180688621548613905737599514169592395304960) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2180688621548613905737599514169592395304960) ec83087_5791_1_1659) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2180688621548613905737599514169592395304960) ec83087_5791_1_1659 (ec83087_5791_1_1417 p) (ec83087_5791_1_4815 p m ν t)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4846 :
    Nat :=
  Nat.add ec83087_5791_1_4602 ec83087_5791_1_4401

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4847 :
    OAI.NumberTheory.ABC.Effective.Params → Nat → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2180764680584627599501775473256350867788480) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2180764680584627599501775473256350867788480) ec83087_5791_1_1664) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2180764680584627599501775473256350867788480) ec83087_5791_1_1664 ec83087_5791_1_142 (ec83087_5791_1_4828 p m t)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4848 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 598964908607838392304605369957603083020) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 598964908607838392304605369957603083020) ec83087_5791_1_1543) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 598964908607838392304605369957603083020) ec83087_5791_1_1543 (ec83087_5791_1_362 p) (ec83087_5791_1_4830 p m ν ℓ t)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4849 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 998274847679730653841008949929406270800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 998274847679730653841008949929406270800) ec83087_5791_1_1565) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 998274847679730653841008949929406270800) ec83087_5791_1_1565 (ec83087_5791_1_362 p) (ec83087_5791_1_4831 p m ν ℓ t)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4850 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7986198781437845230728071599434498062400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7986198781437845230728071599434498062400) ec83087_5791_1_1552) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7986198781437845230728071599434498062400) ec83087_5791_1_1552 (ec83087_5791_1_362 p) (ec83087_5791_1_4832 p m ν ℓ t)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4851 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 998274847679730653841008949929312267600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 998274847679730653841008949929312267600) ec83087_5791_1_1570) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 998274847679730653841008949929312267600) ec83087_5791_1_1570 (ec83087_5791_1_362 p) (ec83087_5791_1_4833 p m ν ℓ t)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4854 :
    Nat :=
  Nat.add ec83087_5791_1_4556 ec83087_5791_1_4495

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4855 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 98085409592356419987663645644701443563950080) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 98085409592356419987663645644701443563950080) ec83087_5791_1_1657) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 98085409592356419987663645644701443563950080) ec83087_5791_1_1657 (ec83087_5791_1_1417 p) (ec83087_5791_1_4821 p m ν ℓ)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4856 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 98085409592356419987663645644696289603194880) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 98085409592356419987663645644696289603194880) ec83087_5791_1_1680) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 98085409592356419987663645644696289603194880) ec83087_5791_1_1680 (ec83087_5791_1_1417 p) (ec83087_5791_1_4820 p m ν ℓ)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4857 :
    Nat :=
  Nat.add ec83087_5791_1_4528 ec83087_5791_1_4510

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4858 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 29948245430391919615230268497876222836) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29948245430391919615230268497876222836) ec83087_5791_1_1420) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 29948245430391919615230268497876222836) ec83087_5791_1_1420 (ec83087_5791_1_157 p) (ec83087_5791_1_4844 p m ν ℓ t)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4859 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 99827484767973065384100894992936468524) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 99827484767973065384100894992936468524) ec83087_5791_1_1571) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 99827484767973065384100894992936468524) ec83087_5791_1_1571 (ec83087_5791_1_2393 m ν t) (ec83087_5791_1_4803 p m ν ℓ t)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4860 :
    Nat :=
  Nat.add ec83087_5791_1_4600 ec83087_5791_1_4463

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4861 :
    OAI.NumberTheory.ABC.Effective.Params → Nat → Nat → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 23768448754279301208141808232672993280) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23768448754279301208141808232672993280) ec83087_5791_1_1730) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 23768448754279301208141808232672993280) ec83087_5791_1_1730 (ec83087_5791_1_1315 p) (ec83087_5791_1_4835 p m ν t)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4862 :
    Nat :=
  Nat.add ec83087_5791_1_4436 ec83087_5791_1_4612

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4863 :
    Nat :=
  Nat.add ec83087_5791_1_4619 ec83087_5791_1_4419

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4864 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 998274847679730653841008949929406270800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 998274847679730653841008949929406270800) ec83087_5791_1_1597) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 998274847679730653841008949929406270800) ec83087_5791_1_1597 ec83087_5791_1_150 (ec83087_5791_1_4849 p m ν ℓ t)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4865 :
    Nat :=
  Nat.add ec83087_5791_1_4534 ec83087_5791_1_4553

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4866 :
    Nat :=
  Nat.add ec83087_5791_1_4336 ec83087_5791_1_4682

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4867 :
    Nat :=
  Nat.add ec83087_5791_1_4502 ec83087_5791_1_4604

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4868 :
    Nat :=
  Nat.add ec83087_5791_1_4571 ec83087_5791_1_4530

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4869 :
    Nat :=
  Nat.add ec83087_5791_1_4570 ec83087_5791_1_4529

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4870 :
    OAI.NumberTheory.ABC.Effective.Params → Nat → Nat → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2180688621548613905737599514169592395304960) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2180688621548613905737599514169592395304960) ec83087_5791_1_1712) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2180688621548613905737599514169592395304960) ec83087_5791_1_1712 (ec83087_5791_1_1315 p) (ec83087_5791_1_4845 p m ν t)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4871 :
    Nat :=
  Nat.add ec83087_5791_1_4605 ec83087_5791_1_4514

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4872 :
    OAI.NumberTheory.ABC.Effective.Params → Nat → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2180764680584627599501775473256350867788480) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2180764680584627599501775473256350867788480) ec83087_5791_1_1722) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2180764680584627599501775473256350867788480) ec83087_5791_1_1722 (ec83087_5791_1_1301 p) (ec83087_5791_1_4847 p m t)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4873 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 29948245430391919615230268497876222836) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29948245430391919615230268497876222836) ec83087_5791_1_1472) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 29948245430391919615230268497876222836) ec83087_5791_1_1472 (ec83087_5791_1_1299 p) (ec83087_5791_1_4858 p m ν ℓ t)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4874 :
    Nat :=
  Nat.add ec83087_5791_1_4554 ec83087_5791_1_4583

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4875 :
    Nat :=
  Nat.add ec83087_5791_1_4555 ec83087_5791_1_4584

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4876 :
    Nat :=
  Nat.add ec83087_5791_1_4568 ec83087_5791_1_4585

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4877 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 98085409592356419987663645644696289603194880) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 98085409592356419987663645644696289603194880) ec83087_5791_1_1717) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 98085409592356419987663645644696289603194880) ec83087_5791_1_1717 (ec83087_5791_1_1315 p) (ec83087_5791_1_4856 p m ν ℓ)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4878 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 98085409592356419987663645644701443563950080) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 98085409592356419987663645644701443563950080) ec83087_5791_1_1723) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 98085409592356419987663645644701443563950080) ec83087_5791_1_1723 (ec83087_5791_1_1315 p) (ec83087_5791_1_4855 p m ν ℓ)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4879 :
    OAI.NumberTheory.ABC.Effective.Params → Nat → Nat → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 23768448754279301208141808232672993280) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23768448754279301208141808232672993280) ec83087_5791_1_1770) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 23768448754279301208141808232672993280) ec83087_5791_1_1770 (ec83087_5791_1_157 p) (ec83087_5791_1_4861 p m ν t)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4880 :
    Nat :=
  Nat.add ec83087_5791_1_4629 ec83087_5791_1_4504

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4883 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 29948245430391919615230268497876222836) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29948245430391919615230268497876222836) ec83087_5791_1_1515) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 29948245430391919615230268497876222836) ec83087_5791_1_1515 (ec83087_5791_1_152 p) (ec83087_5791_1_4873 p m ν ℓ t)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4884 :
    OAI.NumberTheory.ABC.Effective.Params → Nat → Nat → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2180688621548613905737599514169592395304960) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2180688621548613905737599514169592395304960) ec83087_5791_1_1765) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2180688621548613905737599514169592395304960) ec83087_5791_1_1765 (ec83087_5791_1_157 p) (ec83087_5791_1_4870 p m ν t)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4885 :
    Nat :=
  Nat.add ec83087_5791_1_4509 ec83087_5791_1_4641

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4886 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7986198781437845230728071599434498062400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7986198781437845230728071599434498062400) ec83087_5791_1_1593) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7986198781437845230728071599434498062400) ec83087_5791_1_1593 (ec83087_5791_1_2393 m ν t) (ec83087_5791_1_4850 p m ν ℓ t)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4887 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 598964908607838392304605369957603083020) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 598964908607838392304605369957603083020) ec83087_5791_1_1604) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 598964908607838392304605369957603083020) ec83087_5791_1_1604 (ec83087_5791_1_2393 m ν t) (ec83087_5791_1_4848 p m ν ℓ t)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4888 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 998274847679730653841008949929312267600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 998274847679730653841008949929312267600) ec83087_5791_1_1595) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 998274847679730653841008949929312267600) ec83087_5791_1_1595 (ec83087_5791_1_2393 m ν t) (ec83087_5791_1_4851 p m ν ℓ t)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4889 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 99827484767973065384100894992936468524) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 99827484767973065384100894992936468524) ec83087_5791_1_1592) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 99827484767973065384100894992936468524) ec83087_5791_1_1592 (ec83087_5791_1_2462 m ν t) (ec83087_5791_1_4859 p m ν ℓ t)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4890 :
    OAI.NumberTheory.ABC.Effective.Params → Nat → Nat → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 23768448754279301208141808232672993280) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23768448754279301208141808232672993280) ec83087_5791_1_1827) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 23768448754279301208141808232672993280) ec83087_5791_1_1827 (ec83087_5791_1_262 m) (ec83087_5791_1_4879 p m ν t)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4891 :
    OAI.NumberTheory.ABC.Effective.Params → Nat → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2180764680584627599501775473256350867788480) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2180764680584627599501775473256350867788480) ec83087_5791_1_1777) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2180764680584627599501775473256350867788480) ec83087_5791_1_1777 (ec83087_5791_1_1418 p) (ec83087_5791_1_4872 p m t)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4892 :
    Nat :=
  Nat.add ec83087_5791_1_4610 ec83087_5791_1_4613

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4893 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 29948245430391919615230268497876222836) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29948245430391919615230268497876222836) ec83087_5791_1_1550) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 29948245430391919615230268497876222836) ec83087_5791_1_1550 (ec83087_5791_1_362 p) (ec83087_5791_1_4883 p m ν ℓ t)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4894 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7986198781437845230728071599436872923200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7986198781437845230728071599436872923200) ec83087_5791_1_1389) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7986198781437845230728071599436872923200) ec83087_5791_1_1389 (ec83087_5791_1_3738 p m ν ℓ t) (ec83087_5791_1_4825 p m ν ℓ t)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4895 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 998274847679730653841008949929406270800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 998274847679730653841008949929406270800) ec83087_5791_1_1637) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 998274847679730653841008949929406270800) ec83087_5791_1_1637 (ec83087_5791_1_2393 m ν t) (ec83087_5791_1_4864 p m ν ℓ t)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4896 :
    OAI.NumberTheory.ABC.Effective.Params → Nat → Nat → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2180688621548613905737599514169592395304960) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2180688621548613905737599514169592395304960) ec83087_5791_1_1820) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2180688621548613905737599514169592395304960) ec83087_5791_1_1820 (ec83087_5791_1_262 m) (ec83087_5791_1_4884 p m ν t)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4897 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 98085409592356419987663645644696289603194880) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 98085409592356419987663645644696289603194880) ec83087_5791_1_1776) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 98085409592356419987663645644696289603194880) ec83087_5791_1_1776 (ec83087_5791_1_1845 p m ν ℓ) (ec83087_5791_1_4877 p m ν ℓ)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4898 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 98085409592356419987663645644701443563950080) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 98085409592356419987663645644701443563950080) ec83087_5791_1_1774) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 98085409592356419987663645644701443563950080) ec83087_5791_1_1774 (ec83087_5791_1_1845 p m ν ℓ) (ec83087_5791_1_4878 p m ν ℓ)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4900 :
    Nat :=
  Nat.add ec83087_5791_1_4649 ec83087_5791_1_4591

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4901 :
    OAI.NumberTheory.ABC.Effective.Params → Nat → Nat → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 23768448754279301208141808232672993280) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23768448754279301208141808232672993280) ec83087_5791_1_1862) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 23768448754279301208141808232672993280) ec83087_5791_1_1862 (ec83087_5791_1_362 p) (ec83087_5791_1_4890 p m ν t)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4902 :
    OAI.NumberTheory.ABC.Effective.Params → Nat → Nat → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2180764680584627599501775473256350867788480) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2180764680584627599501775473256350867788480) ec83087_5791_1_1828) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2180764680584627599501775473256350867788480) ec83087_5791_1_1828 (ec83087_5791_1_289 ν) (ec83087_5791_1_4891 p m t)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4903 :
    Nat :=
  Nat.add ec83087_5791_1_4729 ec83087_5791_1_4493

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4904 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 99827484767973065384100894992936468524) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 99827484767973065384100894992936468524) ec83087_5791_1_1643) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 99827484767973065384100894992936468524) ec83087_5791_1_1643 (ec83087_5791_1_1601 p) (ec83087_5791_1_4889 p m ν ℓ t)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4905 :
    Nat :=
  Nat.add ec83087_5791_1_4648 ec83087_5791_1_4615

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4906 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7986198781437845230728071599436872923200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7986198781437845230728071599436872923200) ec83087_5791_1_1471) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7986198781437845230728071599436872923200) ec83087_5791_1_1471 (ec83087_5791_1_1578 m) (ec83087_5791_1_4894 p m ν ℓ t)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4907 :
    OAI.NumberTheory.ABC.Effective.Params → Nat → Nat → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2180688621548613905737599514169592395304960) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2180688621548613905737599514169592395304960) ec83087_5791_1_1880) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2180688621548613905737599514169592395304960) ec83087_5791_1_1880 (ec83087_5791_1_362 p) (ec83087_5791_1_4896 p m ν t)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4908 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7986198781437845230728071599434498062400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7986198781437845230728071599434498062400) ec83087_5791_1_1629) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7986198781437845230728071599434498062400) ec83087_5791_1_1629 (ec83087_5791_1_2462 m ν t) (ec83087_5791_1_4886 p m ν ℓ t)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4909 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 598964908607838392304605369957603083020) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 598964908607838392304605369957603083020) ec83087_5791_1_1628) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 598964908607838392304605369957603083020) ec83087_5791_1_1628 (ec83087_5791_1_2462 m ν t) (ec83087_5791_1_4887 p m ν ℓ t)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4910 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 998274847679730653841008949929312267600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 998274847679730653841008949929312267600) ec83087_5791_1_1618) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 998274847679730653841008949929312267600) ec83087_5791_1_1618 (ec83087_5791_1_2462 m ν t) (ec83087_5791_1_4888 p m ν ℓ t)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4911 :
    Nat :=
  Nat.add ec83087_5791_1_4391 ec83087_5791_1_4777

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4912 :
    Nat :=
  Nat.add ec83087_5791_1_4390 ec83087_5791_1_4776

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4913 :
    Nat :=
  Nat.add ec83087_5791_1_4420 ec83087_5791_1_4764

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4914 :
    Nat :=
  Nat.add ec83087_5791_1_4468 ec83087_5791_1_4746

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4915 :
    Nat :=
  Nat.add ec83087_5791_1_4426 ec83087_5791_1_4763

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4916 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 98085409592356419987663645644696289603194880) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 98085409592356419987663645644696289603194880) ec83087_5791_1_1815) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 98085409592356419987663645644696289603194880) ec83087_5791_1_1815 (ec83087_5791_1_1304 p) (ec83087_5791_1_4897 p m ν ℓ)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4917 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 98085409592356419987663645644701443563950080) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 98085409592356419987663645644701443563950080) ec83087_5791_1_1824) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 98085409592356419987663645644701443563950080) ec83087_5791_1_1824 (ec83087_5791_1_1304 p) (ec83087_5791_1_4898 p m ν ℓ)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4918 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 29948245430391919615230268497876222836) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29948245430391919615230268497876222836) ec83087_5791_1_1585) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 29948245430391919615230268497876222836) ec83087_5791_1_1585 (ec83087_5791_1_2393 m ν t) (ec83087_5791_1_4893 p m ν ℓ t)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4919 :
    OAI.NumberTheory.ABC.Effective.Params → Nat → Nat → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2180764680584627599501775473256350867788480) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2180764680584627599501775473256350867788480) ec83087_5791_1_1866) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2180764680584627599501775473256350867788480) ec83087_5791_1_1866 (ec83087_5791_1_1316 p) (ec83087_5791_1_4902 p m ν t)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4920 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 99827484767973065384100894992936468524) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 99827484767973065384100894992936468524) ec83087_5791_1_1679) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 99827484767973065384100894992936468524) ec83087_5791_1_1679 (ec83087_5791_1_1308 p) (ec83087_5791_1_4904 p m ν ℓ t)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4921 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7986198781437845230728071599436872923200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7986198781437845230728071599436872923200) ec83087_5791_1_1513) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7986198781437845230728071599436872923200) ec83087_5791_1_1513 (ec83087_5791_1_1418 p) (ec83087_5791_1_4906 p m ν ℓ t)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4922 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 998274847679730653841008949929406270800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 998274847679730653841008949929406270800) ec83087_5791_1_1683) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 998274847679730653841008949929406270800) ec83087_5791_1_1683 (ec83087_5791_1_2462 m ν t) (ec83087_5791_1_4895 p m ν ℓ t)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4923 :
    Nat :=
  Nat.add ec83087_5791_1_4618 ec83087_5791_1_4716

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4926 :
    Nat :=
  Nat.add ec83087_5791_1_4620 ec83087_5791_1_4722

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4928 :
    Nat :=
  Nat.add ec83087_5791_1_4634 ec83087_5791_1_4714

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4929 :
    Nat :=
  Nat.add ec83087_5791_1_4635 ec83087_5791_1_4713

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4930 :
    Nat :=
  Nat.add ec83087_5791_1_4636 ec83087_5791_1_4715

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4931 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 998274847679730653841008949929312267600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 998274847679730653841008949929312267600) ec83087_5791_1_1663) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 998274847679730653841008949929312267600) ec83087_5791_1_1663 (ec83087_5791_1_1601 p) (ec83087_5791_1_4910 p m ν ℓ t)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4932 :
    Nat :=
  Nat.add ec83087_5791_1_4669 ec83087_5791_1_4689

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4933 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7986198781437845230728071599434498062400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7986198781437845230728071599434498062400) ec83087_5791_1_1665) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7986198781437845230728071599434498062400) ec83087_5791_1_1665 (ec83087_5791_1_1601 p) (ec83087_5791_1_4908 p m ν ℓ t)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4934 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 598964908607838392304605369957603083020) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 598964908607838392304605369957603083020) ec83087_5791_1_1655) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 598964908607838392304605369957603083020) ec83087_5791_1_1655 (ec83087_5791_1_1601 p) (ec83087_5791_1_4909 p m ν ℓ t)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4935 :
    Nat :=
  Nat.add ec83087_5791_1_4691 ec83087_5791_1_4661

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4940 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 99827484767973065384100894992936468524) ec83087_5791_1_1738 (ec83087_5791_1_4920 p m ν ℓ t)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4949 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7986198781437845230728071599436872923200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7986198781437845230728071599436872923200) ec83087_5791_1_1567) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7986198781437845230728071599436872923200) ec83087_5791_1_1567 (ec83087_5791_1_289 ν) (ec83087_5791_1_4921 p m ν ℓ t)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4950 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 998274847679730653841008949929406270800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 998274847679730653841008949929406270800) ec83087_5791_1_1718) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 998274847679730653841008949929406270800) ec83087_5791_1_1718 ec83087_5791_1_146 (ec83087_5791_1_4922 p m ν ℓ t)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4951 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 98085409592356419987663645644696289603194880) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 98085409592356419987663645644696289603194880) ec83087_5791_1_1869) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 98085409592356419987663645644696289603194880) ec83087_5791_1_1869 (ec83087_5791_1_1591 p m ℓ) (ec83087_5791_1_4916 p m ν ℓ)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4952 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 98085409592356419987663645644701443563950080) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 98085409592356419987663645644701443563950080) ec83087_5791_1_1868) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 98085409592356419987663645644701443563950080) ec83087_5791_1_1868 (ec83087_5791_1_1591 p m ℓ) (ec83087_5791_1_4917 p m ν ℓ)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4954 :
    Nat :=
  Nat.add ec83087_5791_1_4574 ec83087_5791_1_4771

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4955 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 29948245430391919615230268497876222836) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29948245430391919615230268497876222836) ec83087_5791_1_1620) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 29948245430391919615230268497876222836) ec83087_5791_1_1620 (ec83087_5791_1_1601 p) (ec83087_5791_1_4918 p m ν ℓ t)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4956 :
    Nat :=
  Nat.add ec83087_5791_1_4438 ec83087_5791_1_4827

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4957 :
    Nat :=
  Nat.add ec83087_5791_1_4439 ec83087_5791_1_4826

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4959 :
    OAI.NumberTheory.ABC.Effective.Params → Nat → Nat → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2180764680584627599501775473256350867788480) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2180764680584627599501775473256350867788480) ec83087_5791_1_1912) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2180764680584627599501775473256350867788480) ec83087_5791_1_1912 (ec83087_5791_1_1417 p) (ec83087_5791_1_4919 p m ν t)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4960 :
    Nat :=
  Nat.add ec83087_5791_1_4557 ec83087_5791_1_4785

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4961 :
    Nat :=
  Nat.add ec83087_5791_1_4558 ec83087_5791_1_4784

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4962 :
    OAI.NumberTheory.ABC.Effective.Params → Nat → Nat → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 23768448754279301208141808232672993280) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23768448754279301208141808232672993280) ec83087_5791_1_1905) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 23768448754279301208141808232672993280) ec83087_5791_1_1905 (ec83087_5791_1_3169 p) (ec83087_5791_1_4901 p m ν t)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4965 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7986198781437845230728071599434498062400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7986198781437845230728071599434498062400) ec83087_5791_1_1711) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7986198781437845230728071599434498062400) ec83087_5791_1_1711 (ec83087_5791_1_1308 p) (ec83087_5791_1_4933 p m ν ℓ t)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4966 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 998274847679730653841008949929312267600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 998274847679730653841008949929312267600) ec83087_5791_1_1720) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 998274847679730653841008949929312267600) ec83087_5791_1_1720 (ec83087_5791_1_1308 p) (ec83087_5791_1_4931 p m ν ℓ t)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4967 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 598964908607838392304605369957603083020) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 598964908607838392304605369957603083020) ec83087_5791_1_1725) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 598964908607838392304605369957603083020) ec83087_5791_1_1725 (ec83087_5791_1_1308 p) (ec83087_5791_1_4934 p m ν ℓ t)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4968 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 998274847679730653841008949929406270800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 998274847679730653841008949929406270800) ec83087_5791_1_1757) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 998274847679730653841008949929406270800) ec83087_5791_1_1757 ec83087_5791_1_142 (ec83087_5791_1_4950 p m ν ℓ t)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4969 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7986198781437845230728071599436872923200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7986198781437845230728071599436872923200) ec83087_5791_1_1586) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7986198781437845230728071599436872923200) ec83087_5791_1_1586 (ec83087_5791_1_1316 p) (ec83087_5791_1_4949 p m ν ℓ t)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4971 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 98085409592356419987663645644696289603194880) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 98085409592356419987663645644696289603194880) ec83087_5791_1_1894) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 98085409592356419987663645644696289603194880) ec83087_5791_1_1894 (ec83087_5791_1_157 p) (ec83087_5791_1_4951 p m ν ℓ)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4972 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 98085409592356419987663645644701443563950080) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 98085409592356419987663645644701443563950080) ec83087_5791_1_1897) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 98085409592356419987663645644701443563950080) ec83087_5791_1_1897 (ec83087_5791_1_157 p) (ec83087_5791_1_4952 p m ν ℓ)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4973 :
    Nat :=
  Nat.add ec83087_5791_1_4778 ec83087_5791_1_4614

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4974 :
    OAI.NumberTheory.ABC.Effective.Params → Nat → Nat → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2180688621548613905737599514169592395304960) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2180688621548613905737599514169592395304960) ec83087_5791_1_1891) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2180688621548613905737599514169592395304960) ec83087_5791_1_1891 (ec83087_5791_1_3169 p) (ec83087_5791_1_4907 p m ν t)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4975 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 29948245430391919615230268497876222836) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29948245430391919615230268497876222836) ec83087_5791_1_1669) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 29948245430391919615230268497876222836) ec83087_5791_1_1669 (ec83087_5791_1_1308 p) (ec83087_5791_1_4955 p m ν ℓ t)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4976 :
    OAI.NumberTheory.ABC.Effective.Params → Nat → Nat → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2180764680584627599501775473256350867788480) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2180764680584627599501775473256350867788480) ec83087_5791_1_1955) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2180764680584627599501775473256350867788480) ec83087_5791_1_1955 (ec83087_5791_1_1526 m) (ec83087_5791_1_4959 p m ν t)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4977 :
    Nat :=
  Nat.add ec83087_5791_1_4403 ec83087_5791_1_4876

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4978 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7986198781437845230728071599436872923200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7986198781437845230728071599436872923200) ec83087_5791_1_1649) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7986198781437845230728071599436872923200) ec83087_5791_1_1649 (ec83087_5791_1_1417 p) (ec83087_5791_1_4969 p m ν ℓ t)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4979 :
    Nat :=
  Nat.add ec83087_5791_1_4690 ec83087_5791_1_4761

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4980 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7986198781437845230728071599434498062400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7986198781437845230728071599434498062400) ec83087_5791_1_1761) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7986198781437845230728071599434498062400) ec83087_5791_1_1761 (ec83087_5791_1_1534 p) (ec83087_5791_1_4965 p m ν ℓ t)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4981 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 998274847679730653841008949929312267600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 998274847679730653841008949929312267600) ec83087_5791_1_1767) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 998274847679730653841008949929312267600) ec83087_5791_1_1767 (ec83087_5791_1_1534 p) (ec83087_5791_1_4966 p m ν ℓ t)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4982 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 598964908607838392304605369957603083020) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 598964908607838392304605369957603083020) ec83087_5791_1_1763) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 598964908607838392304605369957603083020) ec83087_5791_1_1763 (ec83087_5791_1_1534 p) (ec83087_5791_1_4967 p m ν ℓ t)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4984 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 998274847679730653841008949929406270800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 998274847679730653841008949929406270800) ec83087_5791_1_1821) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 998274847679730653841008949929406270800) ec83087_5791_1_1821 (ec83087_5791_1_1601 p) (ec83087_5791_1_4968 p m ν ℓ t)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4985 :
    Nat :=
  Nat.add ec83087_5791_1_4712 ec83087_5791_1_4752

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4986 :
    Nat :=
  Nat.add ec83087_5791_1_4696 ec83087_5791_1_4760

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4987 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 98085409592356419987663645644701443563950080) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 98085409592356419987663645644701443563950080) ec83087_5791_1_1967) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 98085409592356419987663645644701443563950080) ec83087_5791_1_1967 (ec83087_5791_1_1299 p) (ec83087_5791_1_4972 p m ν ℓ)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4988 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 98085409592356419987663645644696289603194880) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 98085409592356419987663645644696289603194880) ec83087_5791_1_1964) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 98085409592356419987663645644696289603194880) ec83087_5791_1_1964 (ec83087_5791_1_1299 p) (ec83087_5791_1_4971 p m ν ℓ)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4990 :
    Nat :=
  Nat.add ec83087_5791_1_4593 ec83087_5791_1_4839

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4991 :
    Nat :=
  Nat.add ec83087_5791_1_4597 ec83087_5791_1_4838

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4992 :
    OAI.NumberTheory.ABC.Effective.Params → Nat → Nat → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 23768448754279301208141808232672993280) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23768448754279301208141808232672993280) ec83087_5791_1_1932) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 23768448754279301208141808232672993280) ec83087_5791_1_1932 (ec83087_5791_1_1972 p) (ec83087_5791_1_4962 p m ν t)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4993 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 29948245430391919615230268497876222836) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29948245430391919615230268497876222836) ec83087_5791_1_1740) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 29948245430391919615230268497876222836) ec83087_5791_1_1740 (ec83087_5791_1_1534 p) (ec83087_5791_1_4975 p m ν ℓ t)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4994 :
    Nat :=
  Nat.add ec83087_5791_1_4515 ec83087_5791_1_4865

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4995 :
    Nat :=
  Nat.add ec83087_5791_1_4766 ec83087_5791_1_4717

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4996 :
    Nat :=
  Nat.add ec83087_5791_1_4686 ec83087_5791_1_4789

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4997 :
    Nat :=
  Nat.add ec83087_5791_1_4678 ec83087_5791_1_4801

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4998 :
    Nat :=
  Nat.add ec83087_5791_1_4688 ec83087_5791_1_4788

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_4999 :
    Nat :=
  Nat.add ec83087_5791_1_4687 ec83087_5791_1_4787

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_5002 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 598964908607838392304605369957603083020) ec83087_5791_1_1831 (ec83087_5791_1_4982 p m ν ℓ t)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_5006 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7986198781437845230728071599434498062400) ec83087_5791_1_1823 (ec83087_5791_1_4980 p m ν ℓ t)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_5008 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 998274847679730653841008949929312267600) ec83087_5791_1_1818 (ec83087_5791_1_4981 p m ν ℓ t)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_5042 :
    OAI.NumberTheory.ABC.Effective.Params → Nat → Nat → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2180688621548613905737599514169592395304960) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2180688621548613905737599514169592395304960) ec83087_5791_1_1960) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2180688621548613905737599514169592395304960) ec83087_5791_1_1960 (ec83087_5791_1_1972 p) (ec83087_5791_1_4974 p m ν t)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_5043 :
    Nat :=
  Nat.add ec83087_5791_1_4677 ec83087_5791_1_4817

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_5044 :
    Nat :=
  Nat.add ec83087_5791_1_4675 ec83087_5791_1_4816

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_5046 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7986198781437845230728071599436872923200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7986198781437845230728071599436872923200) ec83087_5791_1_1670) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7986198781437845230728071599436872923200) ec83087_5791_1_1670 (ec83087_5791_1_1315 p) (ec83087_5791_1_4978 p m ν ℓ t)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_5047 :
    OAI.NumberTheory.ABC.Effective.Params → Nat → Nat → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2180764680584627599501775473256350867788480) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2180764680584627599501775473256350867788480) ec83087_5791_1_1980) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2180764680584627599501775473256350867788480) ec83087_5791_1_1980 (ec83087_5791_1_1315 p) (ec83087_5791_1_4976 p m ν t)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_5052 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29948245430391919615230268497876222836) ec83087_5791_1_1762 (ec83087_5791_1_4993 p m ν ℓ t)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_5064 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 98085409592356419987663645644696289603194880) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 98085409592356419987663645644696289603194880) ec83087_5791_1_1987) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 98085409592356419987663645644696289603194880) ec83087_5791_1_1987 (ec83087_5791_1_152 p) (ec83087_5791_1_4988 p m ν ℓ)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_5065 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 98085409592356419987663645644701443563950080) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 98085409592356419987663645644701443563950080) ec83087_5791_1_1989) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 98085409592356419987663645644701443563950080) ec83087_5791_1_1989 (ec83087_5791_1_152 p) (ec83087_5791_1_4987 p m ν ℓ)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_5066 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 998274847679730653841008949929406270800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 998274847679730653841008949929406270800) ec83087_5791_1_1865) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 998274847679730653841008949929406270800) ec83087_5791_1_1865 (ec83087_5791_1_1308 p) (ec83087_5791_1_4984 p m ν ℓ t)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_5070 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7986198781437845230728071599436872923200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7986198781437845230728071599436872923200) ec83087_5791_1_1724) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7986198781437845230728071599436872923200) ec83087_5791_1_1724 (ec83087_5791_1_1304 p) (ec83087_5791_1_5046 p m ν ℓ t)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_5071 :
    OAI.NumberTheory.ABC.Effective.Params → Nat → Nat → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2180764680584627599501775473256350867788480) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2180764680584627599501775473256350867788480) ec83087_5791_1_2034) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2180764680584627599501775473256350867788480) ec83087_5791_1_2034 (ec83087_5791_1_157 p) (ec83087_5791_1_5047 p m ν t)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_5075 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 98085409592356419987663645644701443563950080) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 98085409592356419987663645644701443563950080) ec83087_5791_1_2038) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 98085409592356419987663645644701443563950080) ec83087_5791_1_2038 (ec83087_5791_1_262 m) (ec83087_5791_1_5065 p m ν ℓ)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_5076 :
    OAI.NumberTheory.ABC.Effective.Params → Nat → Nat → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 23768448754279301208141808232672993280) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23768448754279301208141808232672993280) ec83087_5791_1_1999) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 23768448754279301208141808232672993280) ec83087_5791_1_1999 (ec83087_5791_1_2103 p) (ec83087_5791_1_4992 p m ν t)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_5077 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 98085409592356419987663645644696289603194880) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 98085409592356419987663645644696289603194880) ec83087_5791_1_2029) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 98085409592356419987663645644696289603194880) ec83087_5791_1_2029 (ec83087_5791_1_262 m) (ec83087_5791_1_5064 p m ν ℓ)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_5079 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 998274847679730653841008949929406270800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 998274847679730653841008949929406270800) ec83087_5791_1_1890) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 998274847679730653841008949929406270800) ec83087_5791_1_1890 (ec83087_5791_1_1534 p) (ec83087_5791_1_5066 p m ν ℓ t)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_5080 :
    OAI.NumberTheory.ABC.Effective.Params → Nat → Nat → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2180688621548613905737599514169592395304960) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2180688621548613905737599514169592395304960) ec83087_5791_1_1977) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2180688621548613905737599514169592395304960) ec83087_5791_1_1977 (ec83087_5791_1_2103 p) (ec83087_5791_1_5042 p m ν t)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_5081 :
    Nat :=
  Nat.add ec83087_5791_1_4759 ec83087_5791_1_4806

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_5082 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7986198781437845230728071599436872923200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7986198781437845230728071599436872923200) ec83087_5791_1_1773) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7986198781437845230728071599436872923200) ec83087_5791_1_1773 (ec83087_5791_1_157 p) (ec83087_5791_1_5070 p m ν ℓ t)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_5084 :
    OAI.NumberTheory.ABC.Effective.Params → Nat → Nat → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2180764680584627599501775473256350867788480) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2180764680584627599501775473256350867788480) ec83087_5791_1_2087) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2180764680584627599501775473256350867788480) ec83087_5791_1_2087 (ec83087_5791_1_262 m) (ec83087_5791_1_5071 p m ν t)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_5086 :
    Nat :=
  Nat.add ec83087_5791_1_4780 ec83087_5791_1_4804

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_5090 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 998274847679730653841008949929406270800) ec83087_5791_1_1942 (ec83087_5791_1_5079 p m ν ℓ t)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_5105 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 98085409592356419987663645644696289603194880) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 98085409592356419987663645644696289603194880) ec83087_5791_1_2075) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 98085409592356419987663645644696289603194880) ec83087_5791_1_2075 (ec83087_5791_1_1317 p ℓ) (ec83087_5791_1_5077 p m ν ℓ)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_5106 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 98085409592356419987663645644701443563950080) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 98085409592356419987663645644701443563950080) ec83087_5791_1_2086) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 98085409592356419987663645644701443563950080) ec83087_5791_1_2086 (ec83087_5791_1_1317 p ℓ) (ec83087_5791_1_5075 p m ν ℓ)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_5109 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7986198781437845230728071599436872923200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7986198781437845230728071599436872923200) ec83087_5791_1_1829) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7986198781437845230728071599436872923200) ec83087_5791_1_1829 (ec83087_5791_1_1299 p) (ec83087_5791_1_5082 p m ν ℓ t)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_5111 :
    Nat :=
  Nat.add ec83087_5791_1_4783 ec83087_5791_1_4829

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_5113 :
    OAI.NumberTheory.ABC.Effective.Params → Nat → Nat → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2180764680584627599501775473256350867788480) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2180764680584627599501775473256350867788480) ec83087_5791_1_2119) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2180764680584627599501775473256350867788480) ec83087_5791_1_2119 (ec83087_5791_1_362 p) (ec83087_5791_1_5084 p m ν t)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_5114 :
    Nat :=
  Nat.add ec83087_5791_1_4737 ec83087_5791_1_4866

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_5115 :
    OAI.NumberTheory.ABC.Effective.Params → Nat → Nat → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 23768448754279301208141808232672993280) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23768448754279301208141808232672993280) ec83087_5791_1_2020) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 23768448754279301208141808232672993280) ec83087_5791_1_2020 (ec83087_5791_1_2462 m ν t) (ec83087_5791_1_5076 p m ν t)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_5116 :
    Nat :=
  Nat.add ec83087_5791_1_4749 ec83087_5791_1_4862

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_5119 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 98085409592356419987663645644696289603194880) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 98085409592356419987663645644696289603194880) ec83087_5791_1_2107) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 98085409592356419987663645644696289603194880) ec83087_5791_1_2107 (ec83087_5791_1_362 p) (ec83087_5791_1_5105 p m ν ℓ)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_5120 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 98085409592356419987663645644701443563950080) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 98085409592356419987663645644701443563950080) ec83087_5791_1_2164) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 98085409592356419987663645644701443563950080) ec83087_5791_1_2164 (ec83087_5791_1_362 p) (ec83087_5791_1_5106 p m ν ℓ)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_5121 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7986198781437845230728071599436872923200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7986198781437845230728071599436872923200) ec83087_5791_1_1872) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7986198781437845230728071599436872923200) ec83087_5791_1_1872 (ec83087_5791_1_152 p) (ec83087_5791_1_5109 p m ν ℓ t)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_5122 :
    OAI.NumberTheory.ABC.Effective.Params → Nat → Nat → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2180688621548613905737599514169592395304960) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2180688621548613905737599514169592395304960) ec83087_5791_1_2030) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2180688621548613905737599514169592395304960) ec83087_5791_1_2030 (ec83087_5791_1_2462 m ν t) (ec83087_5791_1_5080 p m ν t)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_5125 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7986198781437845230728071599436872923200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7986198781437845230728071599436872923200) ec83087_5791_1_1893) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7986198781437845230728071599436872923200) ec83087_5791_1_1893 (ec83087_5791_1_262 m) (ec83087_5791_1_5121 p m ν ℓ t)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_5128 :
    Nat :=
  Nat.add ec83087_5791_1_4868 ec83087_5791_1_4800

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_5129 :
    Nat :=
  Nat.add ec83087_5791_1_4869 ec83087_5791_1_4807

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_5131 :
    Nat :=
  Nat.add ec83087_5791_1_4693 ec83087_5791_1_4911

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_5132 :
    OAI.NumberTheory.ABC.Effective.Params → Nat → Nat → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 23768448754279301208141808232672993280) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23768448754279301208141808232672993280) ec83087_5791_1_2090) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 23768448754279301208141808232672993280) ec83087_5791_1_2090 (ec83087_5791_1_1928 p) (ec83087_5791_1_5115 p m ν t)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_5133 :
    Nat :=
  Nat.add ec83087_5791_1_4695 ec83087_5791_1_4912

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_5134 :
    Nat :=
  Nat.add ec83087_5791_1_4711 ec83087_5791_1_4913

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_5135 :
    OAI.NumberTheory.ABC.Effective.Params → Nat → Nat → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2180688621548613905737599514169592395304960) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2180688621548613905737599514169592395304960) ec83087_5791_1_2067) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2180688621548613905737599514169592395304960) ec83087_5791_1_2067 (ec83087_5791_1_1928 p) (ec83087_5791_1_5122 p m ν t)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_5136 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7986198781437845230728071599436872923200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7986198781437845230728071599436872923200) ec83087_5791_1_1946) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7986198781437845230728071599436872923200) ec83087_5791_1_1946 ec83087_5791_1_148 (ec83087_5791_1_5125 p m ν ℓ t)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_5137 :
    Nat :=
  Nat.add ec83087_5791_1_4721 ec83087_5791_1_4915

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_5140 :
    Nat :=
  Nat.add ec83087_5791_1_4860 ec83087_5791_1_4846

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_5143 :
    Nat :=
  Nat.add ec83087_5791_1_4748 ec83087_5791_1_4903

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_5144 :
    OAI.NumberTheory.ABC.Effective.Params → Nat → Nat → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2180764680584627599501775473256350867788480) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2180764680584627599501775473256350867788480) ec83087_5791_1_2205) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2180764680584627599501775473256350867788480) ec83087_5791_1_2205 (ec83087_5791_1_3169 p) (ec83087_5791_1_5113 p m ν t)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_5145 :
    Nat :=
  Nat.add ec83087_5791_1_4857 ec83087_5791_1_4863

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_5146 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7986198781437845230728071599436872923200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7986198781437845230728071599436872923200) ec83087_5791_1_1997) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7986198781437845230728071599436872923200) ec83087_5791_1_1997 ec83087_5791_1_153 (ec83087_5791_1_5136 p m ν ℓ t)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_5147 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 98085409592356419987663645644701443563950080) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 98085409592356419987663645644701443563950080) ec83087_5791_1_2194) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 98085409592356419987663645644701443563950080) ec83087_5791_1_2194 (ec83087_5791_1_3169 p) (ec83087_5791_1_5120 p m ν ℓ)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_5148 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 98085409592356419987663645644696289603194880) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 98085409592356419987663645644696289603194880) ec83087_5791_1_2217) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 98085409592356419987663645644696289603194880) ec83087_5791_1_2217 (ec83087_5791_1_3169 p) (ec83087_5791_1_5119 p m ν ℓ)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_5150 :
    OAI.NumberTheory.ABC.Effective.Params → Nat → Nat → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 23768448754279301208141808232672993280) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23768448754279301208141808232672993280) ec83087_5791_1_2127) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 23768448754279301208141808232672993280) ec83087_5791_1_2127 (ec83087_5791_1_2219 m ν t) (ec83087_5791_1_5132 p m ν t)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_5151 :
    Nat :=
  Nat.add ec83087_5791_1_4854 ec83087_5791_1_4885

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_5152 :
    OAI.NumberTheory.ABC.Effective.Params → Nat → Nat → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2180688621548613905737599514169592395304960) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2180688621548613905737599514169592395304960) ec83087_5791_1_2118) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2180688621548613905737599514169592395304960) ec83087_5791_1_2118 (ec83087_5791_1_2219 m ν t) (ec83087_5791_1_5135 p m ν t)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_5153 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7986198781437845230728071599436872923200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7986198781437845230728071599436872923200) ec83087_5791_1_2036) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7986198781437845230728071599436872923200) ec83087_5791_1_2036 (ec83087_5791_1_362 p) (ec83087_5791_1_5146 p m ν ℓ t)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_5154 :
    Nat :=
  Nat.add ec83087_5791_1_4871 ec83087_5791_1_4880

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_5155 :
    OAI.NumberTheory.ABC.Effective.Params → Nat → Nat → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2180764680584627599501775473256350867788480) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2180764680584627599501775473256350867788480) ec83087_5791_1_2231) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2180764680584627599501775473256350867788480) ec83087_5791_1_2231 (ec83087_5791_1_1972 p) (ec83087_5791_1_5144 p m ν t)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_5157 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 98085409592356419987663645644696289603194880) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 98085409592356419987663645644696289603194880) ec83087_5791_1_2229) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 98085409592356419987663645644696289603194880) ec83087_5791_1_2229 (ec83087_5791_1_1972 p) (ec83087_5791_1_5148 p m ν ℓ)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_5158 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 98085409592356419987663645644701443563950080) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 98085409592356419987663645644701443563950080) ec83087_5791_1_2241) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 98085409592356419987663645644701443563950080) ec83087_5791_1_2241 (ec83087_5791_1_1972 p) (ec83087_5791_1_5147 p m ν ℓ)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_5159 :
    Nat :=
  Nat.add ec83087_5791_1_4765 ec83087_5791_1_4954

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_5160 :
    OAI.NumberTheory.ABC.Effective.Params → Nat → Nat → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 23768448754279301208141808232672993280) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23768448754279301208141808232672993280) ec83087_5791_1_2187) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 23768448754279301208141808232672993280) ec83087_5791_1_2187 (ec83087_5791_1_1672 p) (ec83087_5791_1_5150 p m ν t)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_5162 :
    Nat :=
  Nat.add ec83087_5791_1_4810 ec83087_5791_1_4929

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_5163 :
    Nat :=
  Nat.add ec83087_5791_1_4809 ec83087_5791_1_4930

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_5164 :
    Nat :=
  Nat.add ec83087_5791_1_4808 ec83087_5791_1_4928

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_5166 :
    OAI.NumberTheory.ABC.Effective.Params → Nat → Nat → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2180688621548613905737599514169592395304960) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2180688621548613905737599514169592395304960) ec83087_5791_1_2204) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2180688621548613905737599514169592395304960) ec83087_5791_1_2204 (ec83087_5791_1_1672 p) (ec83087_5791_1_5152 p m ν t)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_5167 :
    Nat :=
  Nat.add ec83087_5791_1_4819 ec83087_5791_1_4926

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_5168 :
    Nat :=
  Nat.add ec83087_5791_1_4730 ec83087_5791_1_4977

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_5170 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7986198781437845230728071599436872923200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7986198781437845230728071599436872923200) ec83087_5791_1_2085) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7986198781437845230728071599436872923200) ec83087_5791_1_2085 (ec83087_5791_1_2393 m ν t) (ec83087_5791_1_5153 p m ν ℓ t)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_5171 :
    OAI.NumberTheory.ABC.Effective.Params → Nat → Nat → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2180764680584627599501775473256350867788480) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2180764680584627599501775473256350867788480) ec83087_5791_1_2278) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2180764680584627599501775473256350867788480) ec83087_5791_1_2278 (ec83087_5791_1_2103 p) (ec83087_5791_1_5155 p m ν t)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_5172 :
    OAI.NumberTheory.ABC.Effective.Params → Nat → Nat → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 23768448754279301208141808232672993280) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23768448754279301208141808232672993280) ec83087_5791_1_2240) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 23768448754279301208141808232672993280) ec83087_5791_1_2240 (ec83087_5791_1_1601 p) (ec83087_5791_1_5160 p m ν t)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_5173 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 98085409592356419987663645644696289603194880) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 98085409592356419987663645644696289603194880) ec83087_5791_1_2262) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 98085409592356419987663645644696289603194880) ec83087_5791_1_2262 (ec83087_5791_1_2103 p) (ec83087_5791_1_5157 p m ν ℓ)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_5174 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 98085409592356419987663645644701443563950080) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 98085409592356419987663645644701443563950080) ec83087_5791_1_2265) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 98085409592356419987663645644701443563950080) ec83087_5791_1_2265 (ec83087_5791_1_2103 p) (ec83087_5791_1_5158 p m ν ℓ)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_5175 :
    OAI.NumberTheory.ABC.Effective.Params → Nat → Nat → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2180688621548613905737599514169592395304960) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2180688621548613905737599514169592395304960) ec83087_5791_1_2235) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2180688621548613905737599514169592395304960) ec83087_5791_1_2235 (ec83087_5791_1_1601 p) (ec83087_5791_1_5166 p m ν t)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_5177 :
    OAI.NumberTheory.ABC.Effective.Params → Nat → Nat → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 23768448754279301208141808232672993280) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23768448754279301208141808232672993280) ec83087_5791_1_2266) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 23768448754279301208141808232672993280) ec83087_5791_1_2266 (ec83087_5791_1_1308 p) (ec83087_5791_1_5172 p m ν t)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_5178 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7986198781437845230728071599436872923200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7986198781437845230728071599436872923200) ec83087_5791_1_2139) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7986198781437845230728071599436872923200) ec83087_5791_1_2139 (ec83087_5791_1_2462 m ν t) (ec83087_5791_1_5170 p m ν ℓ t)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_5179 :
    Nat :=
  Nat.add ec83087_5791_1_4824 ec83087_5791_1_4990

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_5180 :
    OAI.NumberTheory.ABC.Effective.Params → Nat → Nat → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2180688621548613905737599514169592395304960) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2180688621548613905737599514169592395304960) ec83087_5791_1_2267) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2180688621548613905737599514169592395304960) ec83087_5791_1_2267 (ec83087_5791_1_1308 p) (ec83087_5791_1_5175 p m ν t)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_5181 :
    OAI.NumberTheory.ABC.Effective.Params → Nat → Nat → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2180764680584627599501775473256350867788480) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2180764680584627599501775473256350867788480) ec83087_5791_1_2303) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2180764680584627599501775473256350867788480) ec83087_5791_1_2303 (ec83087_5791_1_2462 m ν t) (ec83087_5791_1_5171 p m ν t)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_5182 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 98085409592356419987663645644696289603194880) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 98085409592356419987663645644696289603194880) ec83087_5791_1_2333) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 98085409592356419987663645644696289603194880) ec83087_5791_1_2333 (ec83087_5791_1_1928 p) (ec83087_5791_1_5173 p m ν ℓ)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_5183 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 98085409592356419987663645644701443563950080) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 98085409592356419987663645644701443563950080) ec83087_5791_1_2325) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 98085409592356419987663645644701443563950080) ec83087_5791_1_2325 (ec83087_5791_1_1928 p) (ec83087_5791_1_5174 p m ν ℓ)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_5184 :
    Nat :=
  Nat.add ec83087_5791_1_4837 ec83087_5791_1_4991

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_5185 :
    Nat :=
  Nat.add ec83087_5791_1_4836 ec83087_5791_1_5043

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_5187 :
    OAI.NumberTheory.ABC.Effective.Params → Nat → Nat → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 23768448754279301208141808232672993280) ec83087_5791_1_2331 (ec83087_5791_1_5177 p m ν t)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_5204 :
    OAI.NumberTheory.ABC.Effective.Params → Nat → Nat → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2180688621548613905737599514169592395304960) ec83087_5791_1_2316 (ec83087_5791_1_5180 p m ν t)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_5218 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7986198781437845230728071599436872923200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7986198781437845230728071599436872923200) ec83087_5791_1_2185) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7986198781437845230728071599436872923200) ec83087_5791_1_2185 (ec83087_5791_1_2219 m ν t) (ec83087_5791_1_5178 p m ν ℓ t)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_5219 :
    Nat :=
  Nat.add ec83087_5791_1_4867 ec83087_5791_1_5044

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_5221 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 98085409592356419987663645644701443563950080) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 98085409592356419987663645644701443563950080) ec83087_5791_1_2372) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 98085409592356419987663645644701443563950080) ec83087_5791_1_2372 (ec83087_5791_1_1672 p) (ec83087_5791_1_5183 p m ν ℓ)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_5222 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 98085409592356419987663645644696289603194880) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 98085409592356419987663645644696289603194880) ec83087_5791_1_2358) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 98085409592356419987663645644696289603194880) ec83087_5791_1_2358 (ec83087_5791_1_1672 p) (ec83087_5791_1_5182 p m ν ℓ)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_5223 :
    OAI.NumberTheory.ABC.Effective.Params → Nat → Nat → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2180764680584627599501775473256350867788480) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2180764680584627599501775473256350867788480) ec83087_5791_1_2369) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2180764680584627599501775473256350867788480) ec83087_5791_1_2369 (ec83087_5791_1_1928 p) (ec83087_5791_1_5181 p m ν t)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_5227 :
    Nat :=
  Nat.add ec83087_5791_1_4892 ec83087_5791_1_4979

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_5229 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7986198781437845230728071599436872923200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7986198781437845230728071599436872923200) ec83087_5791_1_2227) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7986198781437845230728071599436872923200) ec83087_5791_1_2227 (ec83087_5791_1_1601 p) (ec83087_5791_1_5218 p m ν ℓ t)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_5230 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 98085409592356419987663645644701443563950080) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 98085409592356419987663645644701443563950080) ec83087_5791_1_2394) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 98085409592356419987663645644701443563950080) ec83087_5791_1_2394 (ec83087_5791_1_1310 p) (ec83087_5791_1_5221 p m ν ℓ)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_5231 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 98085409592356419987663645644696289603194880) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 98085409592356419987663645644696289603194880) ec83087_5791_1_2387) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 98085409592356419987663645644696289603194880) ec83087_5791_1_2387 (ec83087_5791_1_1310 p) (ec83087_5791_1_5222 p m ν ℓ)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_5232 :
    Nat :=
  Nat.add ec83087_5791_1_4900 ec83087_5791_1_4995

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_5233 :
    Nat :=
  Nat.add ec83087_5791_1_4905 ec83087_5791_1_4985

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_5234 :
    Nat :=
  Nat.add ec83087_5791_1_4957 ec83087_5791_1_4960

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_5235 :
    Nat :=
  Nat.add ec83087_5791_1_4956 ec83087_5791_1_4961

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_5236 :
    OAI.NumberTheory.ABC.Effective.Params → Nat → Nat → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2180764680584627599501775473256350867788480) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2180764680584627599501775473256350867788480) ec83087_5791_1_2409) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2180764680584627599501775473256350867788480) ec83087_5791_1_2409 (ec83087_5791_1_2219 m ν t) (ec83087_5791_1_5223 p m ν t)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_5237 :
    Nat :=
  Nat.add ec83087_5791_1_4935 ec83087_5791_1_4973

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_5238 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7986198781437845230728071599436872923200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7986198781437845230728071599436872923200) ec83087_5791_1_2259) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7986198781437845230728071599436872923200) ec83087_5791_1_2259 (ec83087_5791_1_1308 p) (ec83087_5791_1_5229 p m ν ℓ t)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_5239 :
    Nat :=
  Nat.add ec83087_5791_1_4923 ec83087_5791_1_4986

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_5240 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 98085409592356419987663645644701443563950080) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 98085409592356419987663645644701443563950080) ec83087_5791_1_2450) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 98085409592356419987663645644701443563950080) ec83087_5791_1_2450 (ec83087_5791_1_1601 p) (ec83087_5791_1_5230 p m ν ℓ)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_5241 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 98085409592356419987663645644696289603194880) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 98085409592356419987663645644696289603194880) ec83087_5791_1_2451) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 98085409592356419987663645644696289603194880) ec83087_5791_1_2451 (ec83087_5791_1_1601 p) (ec83087_5791_1_5231 p m ν ℓ)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_5243 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7986198781437845230728071599436872923200) ec83087_5791_1_2314 (ec83087_5791_1_5238 p m ν ℓ t)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_5258 :
    OAI.NumberTheory.ABC.Effective.Params → Nat → Nat → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2180764680584627599501775473256350867788480) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2180764680584627599501775473256350867788480) ec83087_5791_1_2446) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2180764680584627599501775473256350867788480) ec83087_5791_1_2446 (ec83087_5791_1_1672 p) (ec83087_5791_1_5236 p m ν t)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_5259 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 98085409592356419987663645644696289603194880) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 98085409592356419987663645644696289603194880) ec83087_5791_1_2521) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 98085409592356419987663645644696289603194880) ec83087_5791_1_2521 (ec83087_5791_1_1308 p) (ec83087_5791_1_5241 p m ν ℓ)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_5260 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 98085409592356419987663645644701443563950080) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 98085409592356419987663645644701443563950080) ec83087_5791_1_2522) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 98085409592356419987663645644701443563950080) ec83087_5791_1_2522 (ec83087_5791_1_1308 p) (ec83087_5791_1_5240 p m ν ℓ)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_5265 :
    Nat :=
  Nat.add ec83087_5791_1_4875 ec83087_5791_1_5131

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_5266 :
    Nat :=
  Nat.add ec83087_5791_1_4874 ec83087_5791_1_5133

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_5268 :
    OAI.NumberTheory.ABC.Effective.Params → Nat → Nat → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2180764680584627599501775473256350867788480) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2180764680584627599501775473256350867788480) ec83087_5791_1_2488) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2180764680584627599501775473256350867788480) ec83087_5791_1_2488 (ec83087_5791_1_1601 p) (ec83087_5791_1_5258 p m ν t)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_5270 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 98085409592356419987663645644696289603194880) ec83087_5791_1_2556 (ec83087_5791_1_5259 p m ν ℓ)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_5273 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 98085409592356419987663645644701443563950080) ec83087_5791_1_2532 (ec83087_5791_1_5260 p m ν ℓ)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_5300 :
    OAI.NumberTheory.ABC.Effective.Params → Nat → Nat → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2180764680584627599501775473256350867788480) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2180764680584627599501775473256350867788480) ec83087_5791_1_2546) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2180764680584627599501775473256350867788480) ec83087_5791_1_2546 (ec83087_5791_1_1308 p) (ec83087_5791_1_5268 p m ν t)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_5310 :
    OAI.NumberTheory.ABC.Effective.Params → Nat → Nat → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2180764680584627599501775473256350867788480) ec83087_5791_1_2576 (ec83087_5791_1_5300 p m ν t)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_5328 :
    Nat :=
  Nat.add ec83087_5791_1_4932 ec83087_5791_1_5168

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_5329 :
    Nat :=
  Nat.add ec83087_5791_1_4994 ec83087_5791_1_5154

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_5330 :
    Nat :=
  Nat.add ec83087_5791_1_5081 ec83087_5791_1_5145

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_5331 :
    Nat :=
  Nat.add ec83087_5791_1_5086 ec83087_5791_1_5140

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_5334 :
    Nat :=
  Nat.add ec83087_5791_1_5128 ec83087_5791_1_5134

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_5335 :
    Nat :=
  Nat.add ec83087_5791_1_5129 ec83087_5791_1_5137

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_5336 :
    Nat :=
  Nat.add ec83087_5791_1_5114 ec83087_5791_1_5151

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_5346 :
    Nat :=
  Nat.add ec83087_5791_1_5143 ec83087_5791_1_5237

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_5348 :
    Nat :=
  Nat.add ec83087_5791_1_5159 ec83087_5791_1_5239

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_5351 :
    Nat :=
  Nat.add ec83087_5791_1_5179 ec83087_5791_1_5235

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_5352 :
    Nat :=
  Nat.add ec83087_5791_1_5184 ec83087_5791_1_5234

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_5353 :
    Nat :=
  Nat.add ec83087_5791_1_5185 ec83087_5791_1_5232

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_5355 :
    Nat :=
  Nat.add ec83087_5791_1_5219 ec83087_5791_1_5233

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_5365 :
    Nat :=
  Nat.add ec83087_5791_1_5266 ec83087_5791_1_5334

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_5366 :
    Nat :=
  Nat.add ec83087_5791_1_5265 ec83087_5791_1_5335

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_5369 :
    Nat :=
  Nat.add ec83087_5791_1_5328 ec83087_5791_1_5336

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_5411 :
    Nat :=
  Nat.add ec83087_5791_1_5348 ec83087_5791_1_5369

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_8687 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5791_1_1965 p m ν ℓ

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_8688 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5791_1_3591 p m ν ℓ

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_8689 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5791_1_3574 p m ν ℓ

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_8690 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4753689895926958609367725668041490472) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4753689895926958609367725668041490472) ec83087_5791_1_8) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5791_1_2516 p m ν ℓ

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_8694 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5791_1_2195 p m ν ℓ

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_8695 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5791_1_3403 p m ν ℓ

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_8696 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5791_1_3717 p m ν ℓ

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_8698 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5791_1_2315 p m ν ℓ

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_8700 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5791_1_2192 p m ν ℓ

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_8701 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5791_1_2223 p m ν ℓ

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_8710 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 31357860082525570714130158977032) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 31357860082525570714130158977032) ec83087_5791_1_37) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5791_1_2435 p m ν ℓ

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_8712 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5791_1_3404 p m ν ℓ

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_8714 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5791_1_2145 p m ν ℓ

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_8722 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5791_1_2081 p m ν ℓ

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_8723 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5791_1_2162 p m ν ℓ

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_8743 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 31357860082525570714130163433476) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 31357860082525570714130163433476) ec83087_5791_1_105) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5791_1_2476 p m ν ℓ

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_8746 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 155768910509734579711761634688923270905876) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 155768910509734579711761634688923270905876) ec83087_5791_1_67) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5791_1_2445 p m ν ℓ

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_8756 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5791_1_2292 p m ν ℓ

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_8757 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5791_1_2184 p m ν ℓ

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_8758 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5791_1_1805 p m ν ℓ

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_8759 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 155768910509734579711761634688923248623656) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 155768910509734579711761634688923248623656) ec83087_5791_1_107) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5791_1_2467 p m ν ℓ

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_8761 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5791_1_2336 p m ν ℓ

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_8762 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5791_1_3647 p m ν ℓ

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_8767 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5791_1_1846 p m ν ℓ

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_8773 :
    Nat → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (m : Nat) (t : Int) ↦ ec83087_5791_1_3107 m t

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_8786 :
    Nat → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) ec83087_5791_1_103) :=
  fun (m : Nat) (t : Int) ↦ ec83087_5791_1_2767 m t

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_8790 :
    Nat → Nat → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (m ν : Nat) (t : Int) ↦ ec83087_5791_1_2888 m ν t

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_8809 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5791_1_2145 p m ν ℓ

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_8814 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5791_1_2162 p m ν ℓ

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_8817 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7839465020631392678532541054980) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7839465020631392678532541054980) ec83087_5791_1_46) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5791_1_2471 p m ν ℓ

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_8819 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5791_1_3431 p m ν ℓ

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_8824 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5791_1_2223 p m ν ℓ

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_8835 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5791_1_1965 p m ν ℓ

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_8843 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5791_1_2292 p m ν ℓ

end

end OAI.NumberTheory.ABC.Effective.Fold
end
end


