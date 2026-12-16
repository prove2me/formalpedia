-- Prove2me | Definitions.hex_54.hex_79.Def_OAIQ842AE022
-- name    : OAIQ842AE022
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T01:34:56.681331+00:00
-- url     : https://prove2.me/theorems/5479ab6f-08c9-5293-b747-2add95e09a4c
-- title:
--   Definitions bundle OAIQ842AE022 of the split of OpenAI, The abc conjecture
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.ABC.Effective.log_radical_bound`, `OAI.NumberTheory.ABC.Effective.explicit_abc_bound`, `OAI.NumberTheory.ABC.Effective.strict_cutoff`, `OAI.NumberTheory.ABC.Effective.optimal_multiplier`, `OAI.NumberTheory.ABC.Effective.primrec_maximizers` and `OAI.NumberTheory.ABC.Effective.primrec_optimum`, carved from OpenAI's openai/math development (OpenAI, *The abc conjecture*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 906 declarations of OpenAI's Lean: 906 definitions. The definitions and types are `OAI.NumberTheory.ABC.Effective.Fold.ec83087_5791_1_2519`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_5791_1_2520`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_5791_1_2521`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_5791_1_2522`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_5791_1_2523`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_5791_1_2524`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_5791_1_2525`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_5791_1_2528`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_5791_1_2530`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_5791_1_2532`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_5791_1_2533`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_5791_1_2534`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_5791_1_2535`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_5791_1_2536`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_5791_1_2537`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_5791_1_2538`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_5791_1_2539`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_5791_1_2541`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_5791_1_2542`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_5791_1_2543`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_5791_1_2544`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_5791_1_2545`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_5791_1_2546`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_5791_1_2547`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_5791_1_2548`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_5791_1_2549`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_5791_1_2550`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_5791_1_2551`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_5791_1_2552`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_5791_1_2553`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_5791_1_2554`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_5791_1_2555`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_5791_1_2556`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_5791_1_2557`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_5791_1_2558`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_5791_1_2559`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_5791_1_2560`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_5791_1_2562`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_5791_1_2563`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_5791_1_2564` and 866 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`ABC_Effective_Fold_CongruenceBridge`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ABC/Effective/Fold/CongruenceBridge.lean).
--
--   **Imports.** It imports the bundle `OAIQ842AE021` of this split.
--
--   **Imported by** (directly, in this split): the bundle `OAIQ842AE012`.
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
import Definitions.hex_57.hex_6a.Def_OAIQ842AE021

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
@[reducible] noncomputable def ec83087_5791_1_291 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5791_1_249

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_305 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5791_1_249

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_315 :
    Nat :=
  ec83087_5791_1_260 (nat_lit 1)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_348 :
    Nat :=
  ec83087_5791_1_300 (nat_lit 1)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_356 :
    Nat :=
  ec83087_5791_1_268 (nat_lit 1)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_357 :
    Nat :=
  ec83087_5791_1_309 (nat_lit 1)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2519 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 98085409592356419987663645644696289603194880) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 98085409592356419987663645644696289603194880) ec83087_5791_1_47) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 98085409592356419987663645644696289603194880) ec83087_5791_1_47 (ec83087_5791_1_2145 p m ν ℓ) ec83087_5791_1_871

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2520 :
    Nat :=
  ec83087_5791_1_2343 ec83087_5791_1_416

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2521 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 98085409592356419987663645644696289603194880) ec83087_5791_1_2451

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2522 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 98085409592356419987663645644701443563950080) ec83087_5791_1_2450

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2523 :
    Nat :=
  ec83087_5791_1_1835 ec83087_5791_1_1512

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2524 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 956965944901293051578679308) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 956965944901293051578679308) ec83087_5791_1_59) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 956965944901293051578679308) ec83087_5791_1_59 (ec83087_5791_1_2145 p m ν ℓ) ec83087_5791_1_747

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2525 :
    Nat :=
  ec83087_5791_1_2346 ec83087_5791_1_428

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2528 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 1996549695359461307357134375384827719679)) ec83087_5791_1_2464

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2530 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  ec83087_5791_1_645 ec83087_5791_1_2310

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2532 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 98085409592356419987663645644701443563950080) ec83087_5791_1_2522

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2533 :
    Nat :=
  Nat.mul (nat_lit 3) ec83087_5791_1_2517

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2534 :
    Nat :=
  ec83087_5791_1_1843 ec83087_5791_1_1543

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2535 :
    Nat :=
  ec83087_5791_1_1973 ec83087_5791_1_1393

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2536 :
    Nat :=
  ec83087_5791_1_1975 ec83087_5791_1_1393

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2537 :
    Nat :=
  Nat.mul (nat_lit 300) ec83087_5791_1_2525

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2538 :
    Nat :=
  Nat.mul (nat_lit 2) ec83087_5791_1_2520

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2539 :
    Nat :=
  Nat.mul (nat_lit 3) ec83087_5791_1_2490

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2541 :
    Nat :=
  ec83087_5791_1_1839 ec83087_5791_1_1552

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2542 :
    Nat :=
  ec83087_5791_1_1847 ec83087_5791_1_1570

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2543 :
    Nat :=
  Nat.mul (nat_lit 2) ec83087_5791_1_2503

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2544 :
    Nat :=
  Nat.mul (nat_lit 3) ec83087_5791_1_2512

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2545 :
    Nat :=
  Nat.mul (nat_lit 595) ec83087_5791_1_2505

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2546 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2180764680584627599501775473256350867788480) ec83087_5791_1_2488

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2547 :
    Nat :=
  Nat.mul (nat_lit 10000) ec83087_5791_1_2509

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2548 :
    Nat :=
  ec83087_5791_1_2346 ec83087_5791_1_616

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2549 :
    Nat :=
  Nat.mul (nat_lit 300) ec83087_5791_1_2493

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2550 :
    Nat :=
  ec83087_5791_1_2339 ec83087_5791_1_541

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2551 :
    Nat :=
  ec83087_5791_1_1835 ec83087_5791_1_1543

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2552 :
    Nat :=
  ec83087_5791_1_2343 ec83087_5791_1_593

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2553 :
    Nat :=
  ec83087_5791_1_2342 ec83087_5791_1_541

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2554 :
    Nat :=
  ec83087_5791_1_1806 ec83087_5791_1_1585

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2555 :
    Nat :=
  ec83087_5791_1_1851 ec83087_5791_1_1570

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2556 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 98085409592356419987663645644696289603194880) ec83087_5791_1_2521

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2557 :
    Nat :=
  ec83087_5791_1_1754 ec83087_5791_1_1643

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2558 :
    Nat :=
  ec83087_5791_1_2349 ec83087_5791_1_616

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2559 :
    Nat :=
  Nat.mul (nat_lit 65536) ec83087_5791_1_2489

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2560 :
    Nat :=
  Nat.mul (nat_lit 100) ec83087_5791_1_2496

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2562 :
    Nat :=
  ec83087_5791_1_2340 ec83087_5791_1_593

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2563 :
    Nat :=
  ec83087_5791_1_1804 ec83087_5791_1_1585

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2564 :
    Nat :=
  Nat.mul (nat_lit 1) ec83087_5791_1_2505

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2565 :
    Nat :=
  ec83087_5791_1_1751 ec83087_5791_1_1643

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2566 :
    Nat :=
  ec83087_5791_1_1837 ec83087_5791_1_1552

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2567 :
    Nat :=
  Nat.add ec83087_5791_1_1771 ec83087_5791_1_1589

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2568 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5791_1_2532

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2569 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5791_1_2556

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2570 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5791_1_2556

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2571 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5791_1_2532

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2572 :
    Nat :=
  Nat.mul (nat_lit 10) ec83087_5791_1_2554

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2573 :
    Nat :=
  ec83087_5791_1_1839 ec83087_5791_1_1593

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2574 :
    Nat :=
  Nat.mul (nat_lit 150) ec83087_5791_1_2535

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2575 :
    Nat :=
  ec83087_5791_1_1973 ec83087_5791_1_1477

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2576 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2180764680584627599501775473256350867788480) ec83087_5791_1_2546

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2578 :
    Nat :=
  Nat.mul (nat_lit 65536) ec83087_5791_1_2548

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2579 :
    Nat :=
  ec83087_5791_1_1754 ec83087_5791_1_1679

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2580 :
    Nat :=
  ec83087_5791_1_2343 ec83087_5791_1_905

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2581 :
    Nat :=
  ec83087_5791_1_2571 (nat_lit 1)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2583 :
    Nat :=
  ec83087_5791_1_2569 (nat_lit 1)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2584 :
    Nat :=
  ec83087_5791_1_1804 ec83087_5791_1_1620

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2585 :
    Nat :=
  ec83087_5791_1_2342 ec83087_5791_1_873

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2586 :
    Nat :=
  ec83087_5791_1_2339 ec83087_5791_1_873

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2587 :
    Nat :=
  ec83087_5791_1_1843 ec83087_5791_1_1604

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2588 :
    Nat :=
  ec83087_5791_1_2568 (nat_lit 1)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2589 :
    Nat :=
  ec83087_5791_1_2349 ec83087_5791_1_930

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2590 :
    Nat :=
  ec83087_5791_1_1751 ec83087_5791_1_1679

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2592 :
    Nat :=
  ec83087_5791_1_1837 ec83087_5791_1_1593

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2593 :
    Nat :=
  ec83087_5791_1_2346 ec83087_5791_1_930

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2594 :
    Nat :=
  ec83087_5791_1_1835 ec83087_5791_1_1604

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2595 :
    Nat :=
  ec83087_5791_1_1847 ec83087_5791_1_1595

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2597 :
    Nat :=
  ec83087_5791_1_1851 ec83087_5791_1_1595

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2598 :
    Nat :=
  Nat.mul (nat_lit 1000) ec83087_5791_1_2535

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2599 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5791_1_645 (ec83087_5791_1_2380 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2600 :
    Nat :=
  Nat.mul (nat_lit 65536) ec83087_5791_1_2562

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2601 :
    Nat :=
  ec83087_5791_1_2570 (nat_lit 1)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2602 :
    Nat :=
  ec83087_5791_1_1975 ec83087_5791_1_1477

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2603 :
    Nat :=
  ec83087_5791_1_2340 ec83087_5791_1_905

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2604 :
    Nat :=
  ec83087_5791_1_1806 ec83087_5791_1_1620

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2606 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1178031683010822148) ec83087_5791_1_325 (ec83087_5791_1_2390 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2608 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5791_1_2576

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2610 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48357032784585166988247302148) ec83087_5791_1_409 (ec83087_5791_1_2401 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2618 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 115327369472) ec83087_5791_1_344 (ec83087_5791_1_2407 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2621 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5791_1_2576

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2626 :
    Nat :=
  ec83087_5791_1_2340 ec83087_5791_1_1034

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2628 :
    Nat :=
  Nat.mul (nat_lit 65536) ec83087_5791_1_2585

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2629 :
    Nat :=
  Nat.mul (nat_lit 70) ec83087_5791_1_2581

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2630 :
    Nat :=
  Nat.mul (nat_lit 70) ec83087_5791_1_2601

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2632 :
    Nat :=
  ec83087_5791_1_2339 ec83087_5791_1_1003

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2633 :
    Nat :=
  ec83087_5791_1_2342 ec83087_5791_1_1003

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2634 :
    Nat :=
  Nat.add (nat_lit 0) ec83087_5791_1_2601

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2635 :
    Nat :=
  ec83087_5791_1_1847 ec83087_5791_1_1618

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2636 :
    Nat :=
  Nat.add ec83087_5791_1_1537 ec83087_5791_1_1909

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2637 :
    Nat :=
  Nat.mul (nat_lit 10) ec83087_5791_1_2594

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2638 :
    Nat :=
  Nat.add (nat_lit 0) ec83087_5791_1_2581

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2640 :
    Nat :=
  ec83087_5791_1_2571 ec83087_5791_1_21

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2641 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec83087_5791_1_2581

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2642 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (m : Nat) ↦ ec83087_5791_1_557 (ec83087_5791_1_2425 m)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2643 :
    Nat :=
  ec83087_5791_1_2346 ec83087_5791_1_1063

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2646 :
    Nat :=
  ec83087_5791_1_2569 ec83087_5791_1_47

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2648 :
    Nat :=
  ec83087_5791_1_2570 ec83087_5791_1_47

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2650 :
    Nat :=
  Nat.add ec83087_5791_1_1560 ec83087_5791_1_1906

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2653 :
    Nat :=
  Nat.mul (nat_lit 18446744073709551616) ec83087_5791_1_2588

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2654 :
    Nat :=
  Nat.mul (nat_lit 10000) ec83087_5791_1_2593

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2655 :
    Nat :=
  Nat.mul (nat_lit 10000) ec83087_5791_1_2603

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2656 :
    Nat :=
  ec83087_5791_1_2343 ec83087_5791_1_1034

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2657 :
    Nat :=
  Nat.add ec83087_5791_1_1590 ec83087_5791_1_1863

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2658 :
    Nat :=
  ec83087_5791_1_1806 ec83087_5791_1_1669

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2659 :
    Nat :=
  ec83087_5791_1_1839 ec83087_5791_1_1629

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2660 :
    Nat :=
  ec83087_5791_1_1973 ec83087_5791_1_1516

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2661 :
    Nat :=
  ec83087_5791_1_1975 ec83087_5791_1_1516

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2662 :
    Nat :=
  ec83087_5791_1_2621 (nat_lit 1)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2663 :
    Nat :=
  ec83087_5791_1_1804 ec83087_5791_1_1669

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2664 :
    Nat :=
  ec83087_5791_1_1835 ec83087_5791_1_1628

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2665 :
    Nat :=
  ec83087_5791_1_2608 (nat_lit 1)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2666 :
    Nat :=
  ec83087_5791_1_2568 ec83087_5791_1_21

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2667 :
    Nat :=
  Nat.mul (nat_lit 10) ec83087_5791_1_2595

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2668 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec83087_5791_1_2601

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2669 :
    Nat :=
  ec83087_5791_1_1837 ec83087_5791_1_1629

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2670 :
    Nat :=
  ec83087_5791_1_2349 ec83087_5791_1_1063

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2672 :
    Nat :=
  Nat.mul (nat_lit 18446744073709551616) ec83087_5791_1_2583

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2673 :
    Nat :=
  ec83087_5791_1_1843 ec83087_5791_1_1628

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2674 :
    Nat :=
  Nat.mul (nat_lit 10) ec83087_5791_1_2573

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2676 :
    Nat :=
  ec83087_5791_1_1851 ec83087_5791_1_1618

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2678 :
    Nat :=
  Nat.add ec83087_5791_1_1840 ec83087_5791_1_1638

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2679 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 52) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 52) ec83087_5791_1_24) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 52) ec83087_5791_1_24 (ec83087_5791_1_1314 p) (ec83087_5791_1_2044 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2681 :
    Nat :=
  ec83087_5791_1_2339 ec83087_5791_1_1173

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2682 :
    Nat :=
  ec83087_5791_1_2570 ec83087_5791_1_178

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2683 :
    Nat :=
  Nat.add (nat_lit 0) ec83087_5791_1_2665

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2684 :
    Nat :=
  ec83087_5791_1_2568 ec83087_5791_1_224

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2685 :
    Nat :=
  ec83087_5791_1_2346 ec83087_5791_1_1139

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2686 :
    Nat :=
  ec83087_5791_1_2621 ec83087_5791_1_112

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2687 :
    Nat :=
  Nat.mul (nat_lit 18446744073709551616) ec83087_5791_1_2662

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2688 :
    Nat :=
  ec83087_5791_1_1804 ec83087_5791_1_1740

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2689 :
    Nat :=
  ec83087_5791_1_2340 ec83087_5791_1_1162

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2690 :
    Nat :=
  Nat.mul (nat_lit 65536) ec83087_5791_1_2676

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2691 :
    Nat :=
  ec83087_5791_1_1975 ec83087_5791_1_1565

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2692 :
    Nat :=
  ec83087_5791_1_2349 ec83087_5791_1_1139

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2693 :
    Nat :=
  ec83087_5791_1_1973 ec83087_5791_1_1565

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2694 :
    Nat :=
  Nat.mul (nat_lit 65536) ec83087_5791_1_2673

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2695 :
    Nat :=
  ec83087_5791_1_1837 ec83087_5791_1_1665

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2696 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec83087_5791_1_2665

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2697 :
    Nat :=
  ec83087_5791_1_2342 ec83087_5791_1_1173

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2698 :
    Nat :=
  Nat.mul (nat_lit 3) ec83087_5791_1_2660

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2699 :
    Nat :=
  Nat.mul (nat_lit 65536) ec83087_5791_1_2669

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2700 :
    Nat :=
  ec83087_5791_1_1839 ec83087_5791_1_1665

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2701 :
    Nat :=
  ec83087_5791_1_1847 ec83087_5791_1_1663

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2702 :
    Nat :=
  ec83087_5791_1_2571 ec83087_5791_1_224

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2703 :
    Nat :=
  ec83087_5791_1_2608 ec83087_5791_1_112

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2704 :
    Nat :=
  ec83087_5791_1_2343 ec83087_5791_1_1162

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2705 :
    Nat :=
  ec83087_5791_1_1835 ec83087_5791_1_1655

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2706 :
    Nat :=
  Nat.add ec83087_5791_1_1764 ec83087_5791_1_1710

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2707 :
    Nat :=
  Nat.mul (nat_lit 70) ec83087_5791_1_2665

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2708 :
    Nat :=
  ec83087_5791_1_2569 ec83087_5791_1_178

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2709 :
    Nat :=
  Nat.mul (nat_lit 2) ec83087_5791_1_2665

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2710 :
    Nat :=
  ec83087_5791_1_1843 ec83087_5791_1_1655

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2711 :
    Nat :=
  ec83087_5791_1_1806 ec83087_5791_1_1740

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2712 :
    Nat :=
  ec83087_5791_1_1851 ec83087_5791_1_1663

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2713 :
    Nat :=
  Nat.mul (nat_lit 10000) ec83087_5791_1_2633

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2714 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 24521352398089104992925736054924883434306047)) ec83087_5791_1_2638

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2715 :
    Nat :=
  ec83087_5791_1_49 ec83087_5791_1_2657

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2716 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 24521352398089104992925736054925785377438207)) ec83087_5791_1_2634

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2717 :
    Nat :=
  Nat.mul (nat_lit 406) ec83087_5791_1_2682

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2718 :
    Nat :=
  ec83087_5791_1_2570 ec83087_5791_1_418

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2719 :
    Nat :=
  Nat.mul (nat_lit 1) ec83087_5791_1_2682

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2720 :
    Nat :=
  ec83087_5791_1_2571 ec83087_5791_1_323

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2721 :
    Nat :=
  ec83087_5791_1_1975 ec83087_5791_1_1597

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2722 :
    Nat :=
  ec83087_5791_1_2342 ec83087_5791_1_1202

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2723 :
    Nat :=
  ec83087_5791_1_2349 ec83087_5791_1_1208

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2724 :
    Nat :=
  Nat.mul (nat_lit 406) ec83087_5791_1_2702

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2725 :
    Nat :=
  ec83087_5791_1_2346 ec83087_5791_1_1208

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2726 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5791_1_2220 p m ν ℓ ec83087_5791_1_1365

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2727 :
    Nat :=
  ec83087_5791_1_2339 ec83087_5791_1_1202

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2728 :
    Nat :=
  Nat.mul (nat_lit 1) ec83087_5791_1_2702

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2729 :
    Nat :=
  Nat.mul (nat_lit 100) ec83087_5791_1_2684

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2730 :
    Nat :=
  ec83087_5791_1_2569 ec83087_5791_1_418

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2731 :
    Nat :=
  ec83087_5791_1_1847 ec83087_5791_1_1720

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2732 :
    Nat :=
  ec83087_5791_1_2568 ec83087_5791_1_323

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2733 :
    Nat :=
  ec83087_5791_1_1839 ec83087_5791_1_1711

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2734 :
    Nat :=
  ec83087_5791_1_1835 ec83087_5791_1_1725

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2735 :
    Nat :=
  ec83087_5791_1_1843 ec83087_5791_1_1725

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2736 :
    Nat :=
  Nat.mul (nat_lit 100) ec83087_5791_1_2708

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2737 :
    Nat :=
  ec83087_5791_1_2621 ec83087_5791_1_235

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2738 :
    Nat :=
  ec83087_5791_1_1837 ec83087_5791_1_1711

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2739 :
    Nat :=
  ec83087_5791_1_1973 ec83087_5791_1_1597

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2740 :
    Nat :=
  ec83087_5791_1_2340 ec83087_5791_1_1199

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2741 :
    Nat :=
  ec83087_5791_1_1851 ec83087_5791_1_1720

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2742 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5791_1_2220 p m ν ℓ ec83087_5791_1_1367

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2743 :
    Nat :=
  ec83087_5791_1_2608 ec83087_5791_1_235

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2744 :
    Nat :=
  ec83087_5791_1_2343 ec83087_5791_1_1199

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2745 :
    Nat :=
  Nat.mul (nat_lit 3) ec83087_5791_1_2702

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2746 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 545191170146156899786729007143782398229927)) ec83087_5791_1_2683

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2747 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec83087_5791_1_72) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5791_1_1502 p (ec83087_5791_1_2091 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2748 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 23768448754279301208141808232672993280) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23768448754279301208141808232672993280) ec83087_5791_1_416) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 23768448754279301208141808232672993280) ec83087_5791_1_416 (ec83087_5791_1_410 p) (ec83087_5791_1_2382 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2749 :
    Nat :=
  ec83087_5791_1_89 ec83087_5791_1_2706

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2750 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2180688621548613905737599514169592395304960) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2180688621548613905737599514169592395304960) ec83087_5791_1_428) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2180688621548613905737599514169592395304960) ec83087_5791_1_428 (ec83087_5791_1_410 p) (ec83087_5791_1_2381 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2751 :
    Nat :=
  ec83087_5791_1_2570 ec83087_5791_1_667

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2752 :
    Nat :=
  ec83087_5791_1_2342 ec83087_5791_1_1249

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2753 :
    Nat → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec83087_5791_1_72) :=
  fun (m : Nat) (t : Int) ↦ ec83087_5791_1_246 (ec83087_5791_1_1876 m t) (ec83087_5791_1_1615 m)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2754 :
    Nat :=
  ec83087_5791_1_2346 ec83087_5791_1_1252

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2755 :
    Nat :=
  ec83087_5791_1_1835 ec83087_5791_1_1763

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2756 :
    Nat :=
  ec83087_5791_1_2339 ec83087_5791_1_1249

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2757 :
    Nat :=
  ec83087_5791_1_2571 ec83087_5791_1_689

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2758 :
    Nat :=
  ec83087_5791_1_2621 ec83087_5791_1_425

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2759 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17763960) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17763960) ec83087_5791_1_388) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17763960) ec83087_5791_1_388 ec83087_5791_1_1289 (ec83087_5791_1_2063 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2760 :
    Nat :=
  ec83087_5791_1_1847 ec83087_5791_1_1767

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2761 :
    Nat :=
  ec83087_5791_1_1843 ec83087_5791_1_1763

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2762 :
    Nat :=
  ec83087_5791_1_1837 ec83087_5791_1_1761

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2763 :
    Nat :=
  ec83087_5791_1_1973 ec83087_5791_1_1637

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2764 :
    Nat :=
  Nat.mul (nat_lit 65536) ec83087_5791_1_2730

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2765 :
    Nat :=
  ec83087_5791_1_2343 ec83087_5791_1_1274

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2766 :
    Nat :=
  ec83087_5791_1_1975 ec83087_5791_1_1637

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2767 :
    Nat → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) ec83087_5791_1_103) :=
  fun (m : Nat) (t : Int) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24) ec83087_5791_1_103 (ec83087_5791_1_1876 m t) (ec83087_5791_1_1632 m)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2768 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 179753369602640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 179753369602640) ec83087_5791_1_319) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 179753369602640) ec83087_5791_1_319 (ec83087_5791_1_1381 p) ec83087_5791_1_2018

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2769 :
    Nat :=
  ec83087_5791_1_2568 ec83087_5791_1_689

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2770 :
    Nat :=
  Nat.mul (nat_lit 65536) ec83087_5791_1_2732

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2771 :
    Nat :=
  ec83087_5791_1_2349 ec83087_5791_1_1252

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2772 :
    Nat :=
  ec83087_5791_1_2569 ec83087_5791_1_667

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2773 :
    Nat :=
  ec83087_5791_1_1839 ec83087_5791_1_1761

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2774 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) ec83087_5791_1_417) :=
  fun (m : Nat) ↦ ec83087_5791_1_687 (ec83087_5791_1_144 m) (ec83087_5791_1_2484 m)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2775 :
    Nat :=
  ec83087_5791_1_2608 ec83087_5791_1_425

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2776 :
    Nat :=
  ec83087_5791_1_1851 ec83087_5791_1_1767

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2777 :
    Nat :=
  ec83087_5791_1_2340 ec83087_5791_1_1274

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2778 :
    Nat :=
  Nat.mul (nat_lit 65536) ec83087_5791_1_2737

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2779 :
    Nat :=
  Nat.mul (nat_lit 2) ec83087_5791_1_2751

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2781 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 956965944901293051583135748) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 956965944901293051583135748) ec83087_5791_1_192) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 956965944901293051583135748) ec83087_5791_1_192 (ec83087_5791_1_1534 p) (ec83087_5791_1_1939 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2782 :
    Nat :=
  ec83087_5791_1_2346 ec83087_5791_1_1287

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2784 :
    Nat :=
  Nat.mul (nat_lit 100) ec83087_5791_1_2758

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2786 :
    Nat :=
  ec83087_5791_1_2349 ec83087_5791_1_1287

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2787 :
    Nat :=
  ec83087_5791_1_2608 ec83087_5791_1_612

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2788 :
    Nat :=
  Nat.add ec83087_5791_1_1609 ec83087_5791_1_2011

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2789 :
    Nat :=
  Nat.add ec83087_5791_1_1611 ec83087_5791_1_2019

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2790 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 52) ec83087_5791_1_247 (ec83087_5791_1_2679 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2791 :
    Nat :=
  Nat.add ec83087_5791_1_1714 ec83087_5791_1_1899

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2792 :
    Nat :=
  Nat.add ec83087_5791_1_1613 ec83087_5791_1_2015

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2793 :
    Nat :=
  ec83087_5791_1_2342 ec83087_5791_1_1302

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2794 :
    Nat :=
  ec83087_5791_1_2621 ec83087_5791_1_612

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2795 :
    Nat :=
  ec83087_5791_1_2343 ec83087_5791_1_1309

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2796 :
    Nat :=
  ec83087_5791_1_1975 ec83087_5791_1_1683

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2797 :
    Nat :=
  ec83087_5791_1_2571 ec83087_5791_1_818

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2798 :
    Nat :=
  ec83087_5791_1_2339 ec83087_5791_1_1302

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2799 :
    Nat :=
  Nat.mul (nat_lit 2) ec83087_5791_1_2757

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2800 :
    Nat :=
  ec83087_5791_1_2569 ec83087_5791_1_811

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2801 :
    Nat → Nat → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14507110278097407865502092492780) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14507110278097407865502092492780) ec83087_5791_1_70) :=
  fun (m ν : Nat) (t : Int) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14507110278097407865502092492780) ec83087_5791_1_70 (ec83087_5791_1_2462 m ν t) ec83087_5791_1_776

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2802 :
    Nat :=
  ec83087_5791_1_2340 ec83087_5791_1_1309

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2803 :
    Nat :=
  ec83087_5791_1_1973 ec83087_5791_1_1683

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2804 :
    Nat :=
  ec83087_5791_1_2568 ec83087_5791_1_818

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2805 :
    Nat :=
  Nat.mul (nat_lit 10) ec83087_5791_1_2766

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2806 :
    Nat :=
  Nat.mul (nat_lit 300) ec83087_5791_1_2769

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2807 :
    Nat :=
  Nat.mul (nat_lit 406) ec83087_5791_1_2775

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2808 :
    Nat :=
  Nat.mul (nat_lit 1) ec83087_5791_1_2775

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2809 :
    Nat :=
  ec83087_5791_1_2570 ec83087_5791_1_811

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2810 :
    Nat :=
  Nat.mul (nat_lit 300) ec83087_5791_1_2772

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2811 :
    Nat :=
  ec83087_5791_1_2349 ec83087_5791_1_1343

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2812 :
    Nat :=
  ec83087_5791_1_2608 ec83087_5791_1_836

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2813 :
    Nat :=
  Nat.mul (nat_lit 2) ec83087_5791_1_2787

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2814 :
    Nat :=
  ec83087_5791_1_1973 ec83087_5791_1_1718

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2815 :
    Nat :=
  ec83087_5791_1_2343 ec83087_5791_1_1368

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2816 :
    Nat :=
  ec83087_5791_1_2569 ec83087_5791_1_1068

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2817 :
    Nat :=
  Nat.mul (nat_lit 65536) ec83087_5791_1_2804

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2818 :
    Nat :=
  ec83087_5791_1_2571 ec83087_5791_1_1075

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2819 :
    Nat :=
  ec83087_5791_1_2621 ec83087_5791_1_836

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2820 :
    Nat :=
  ec83087_5791_1_2568 ec83087_5791_1_1075

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2821 :
    Nat :=
  ec83087_5791_1_2346 ec83087_5791_1_1343

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2822 :
    Nat :=
  Nat.mul (nat_lit 300) ec83087_5791_1_2794

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2823 :
    Nat :=
  ec83087_5791_1_2342 ec83087_5791_1_1350

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2824 :
    Nat :=
  Nat.mul (nat_lit 65536) ec83087_5791_1_2803

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2825 :
    Nat :=
  ec83087_5791_1_2570 ec83087_5791_1_1068

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2826 :
    Nat :=
  ec83087_5791_1_1975 ec83087_5791_1_1718

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2827 :
    Nat :=
  Nat.mul (nat_lit 1) ec83087_5791_1_2798

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2828 :
    Nat :=
  Nat.mul (nat_lit 65536) ec83087_5791_1_2800

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2829 :
    Nat :=
  ec83087_5791_1_2339 ec83087_5791_1_1350

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2830 :
    Nat :=
  Nat.add ec83087_5791_1_1651 ec83087_5791_1_2012

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2831 :
    Nat :=
  ec83087_5791_1_2340 ec83087_5791_1_1368

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2832 :
    Nat :=
  ec83087_5791_1_89 ec83087_5791_1_2791

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2833 :
    Nat :=
  Nat.mul (nat_lit 2) ec83087_5791_1_2826

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2834 :
    Nat :=
  Nat.mul (nat_lit 65536) ec83087_5791_1_2819

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2835 :
    Nat :=
  ec83087_5791_1_2569 ec83087_5791_1_1127

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2836 :
    Nat :=
  Nat.add ec83087_5791_1_1910 ec83087_5791_1_1819

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2837 :
    Nat :=
  ec83087_5791_1_2346 ec83087_5791_1_1407

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2838 :
    Nat :=
  ec83087_5791_1_2568 ec83087_5791_1_1150

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2839 :
    Nat :=
  ec83087_5791_1_2340 ec83087_5791_1_1415

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2840 :
    Nat :=
  ec83087_5791_1_1975 ec83087_5791_1_1757

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2841 :
    Nat :=
  ec83087_5791_1_2571 ec83087_5791_1_1150

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2842 :
    Nat :=
  Nat.mul (nat_lit 65536) ec83087_5791_1_2820

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2843 :
    Nat :=
  ec83087_5791_1_2570 ec83087_5791_1_1127

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2844 :
    Nat :=
  Nat.mul (nat_lit 65536) ec83087_5791_1_2821

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2845 :
    Nat :=
  Nat.add ec83087_5791_1_2115 ec83087_5791_1_1589

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2846 :
    Nat :=
  ec83087_5791_1_2339 ec83087_5791_1_1389

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2847 :
    Nat :=
  ec83087_5791_1_1973 ec83087_5791_1_1757

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2848 :
    Nat :=
  ec83087_5791_1_2342 ec83087_5791_1_1389

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2849 :
    Nat :=
  Nat.mul (nat_lit 65536) ec83087_5791_1_2816

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2850 :
    Nat :=
  ec83087_5791_1_2349 ec83087_5791_1_1407

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2851 :
    Nat :=
  Nat.add ec83087_5791_1_1825 ec83087_5791_1_1904

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2852 :
    Nat :=
  ec83087_5791_1_2343 ec83087_5791_1_1415

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2853 :
    Nat :=
  ec83087_5791_1_2608 ec83087_5791_1_995

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2854 :
    Nat :=
  ec83087_5791_1_2621 ec83087_5791_1_995

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2856 :
    Nat :=
  Nat.mul (nat_lit 10000) ec83087_5791_1_2838

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2857 :
    Nat :=
  ec83087_5791_1_1975 ec83087_5791_1_1821

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2858 :
    Nat :=
  Nat.mul (nat_lit 10000) ec83087_5791_1_2854

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2859 :
    Nat :=
  Nat.add ec83087_5791_1_2033 ec83087_5791_1_1737

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2860 :
    Nat :=
  Nat.mul (nat_lit 256) ec83087_5791_1_2847

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2861 :
    Nat :=
  ec83087_5791_1_1973 ec83087_5791_1_1821

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2862 :
    Nat :=
  Nat.mul (nat_lit 2) ec83087_5791_1_2850

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2863 :
    Nat :=
  ec83087_5791_1_2571 ec83087_5791_1_1212

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2864 :
    Nat :=
  ec83087_5791_1_2608 ec83087_5791_1_1159

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2865 :
    Nat :=
  Nat.mul (nat_lit 2) ec83087_5791_1_2852

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2866 :
    Nat :=
  ec83087_5791_1_2569 ec83087_5791_1_1229

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2867 :
    Nat :=
  ec83087_5791_1_2568 ec83087_5791_1_1212

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2868 :
    Nat :=
  ec83087_5791_1_2343 ec83087_5791_1_1454

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2869 :
    Nat :=
  ec83087_5791_1_2570 ec83087_5791_1_1229

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2870 :
    Nat → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec83087_5791_1_172) :=
  fun (m : Nat) (t : Int) ↦ ec83087_5791_1_317 (ec83087_5791_1_1889 m t) ec83087_5791_1_1728

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2871 :
    Nat :=
  ec83087_5791_1_2621 ec83087_5791_1_1159

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2872 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14602141493244828057612) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14602141493244828057612) ec83087_5791_1_398) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14602141493244828057612) ec83087_5791_1_398 (ec83087_5791_1_1308 p) (ec83087_5791_1_2272 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2873 :
    Nat :=
  ec83087_5791_1_2339 ec83087_5791_1_1471

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2874 :
    Nat :=
  Nat.add ec83087_5791_1_1861 ec83087_5791_1_1898

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2875 :
    Nat :=
  Nat.add ec83087_5791_1_1887 ec83087_5791_1_1881

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2876 :
    Nat :=
  ec83087_5791_1_2340 ec83087_5791_1_1454

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2877 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7253555139048703932751046246412) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7253555139048703932751046246412) ec83087_5791_1_327) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7253555139048703932751046246412) ec83087_5791_1_327 (ec83087_5791_1_1308 p) (ec83087_5791_1_2264 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2878 :
    Nat :=
  Nat.mul (nat_lit 10000) ec83087_5791_1_2835

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2879 :
    Nat :=
  ec83087_5791_1_2342 ec83087_5791_1_1471

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2880 :
    Nat :=
  ec83087_5791_1_2346 ec83087_5791_1_1446

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2881 :
    Nat :=
  ec83087_5791_1_2349 ec83087_5791_1_1446

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2887 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 8589934591999)) ec83087_5791_1_2836

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2888 :
    Nat → Nat → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (m ν : Nat) (t : Int) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 14507110278097407865502092492780) ec83087_5791_1_175 (ec83087_5791_1_2801 m ν t)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2892 :
    Nat :=
  ec83087_5791_1_2571 ec83087_5791_1_1261

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2893 :
    Nat :=
  ec83087_5791_1_2570 ec83087_5791_1_1272

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2894 :
    Nat :=
  Nat.add ec83087_5791_1_1468 ec83087_5791_1_2355

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2895 :
    Nat :=
  ec83087_5791_1_2568 ec83087_5791_1_1261

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2896 :
    Nat :=
  ec83087_5791_1_1973 ec83087_5791_1_1865

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2897 :
    Nat :=
  ec83087_5791_1_2346 ec83087_5791_1_1500

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2898 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec83087_5791_1_172) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5791_1_317 ec83087_5791_1_150 (ec83087_5791_1_2747 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2899 :
    Nat :=
  Nat.mul (nat_lit 256) ec83087_5791_1_2876

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2900 :
    Nat :=
  ec83087_5791_1_2349 ec83087_5791_1_1500

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2901 :
    Nat :=
  ec83087_5791_1_2569 ec83087_5791_1_1272

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2902 :
    Nat :=
  Nat.mul (nat_lit 256) ec83087_5791_1_2880

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2903 :
    Nat :=
  Nat.mul (nat_lit 65536) ec83087_5791_1_2871

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2904 :
    Nat :=
  ec83087_5791_1_2339 ec83087_5791_1_1513

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2905 :
    Nat :=
  ec83087_5791_1_2340 ec83087_5791_1_1496

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2906 :
    Nat :=
  ec83087_5791_1_1975 ec83087_5791_1_1865

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2907 :
    Nat :=
  ec83087_5791_1_2343 ec83087_5791_1_1496

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2908 :
    Nat :=
  ec83087_5791_1_2342 ec83087_5791_1_1513

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2911 :
    Nat :=
  ec83087_5791_1_2608 ec83087_5791_1_1219

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2912 :
    Nat :=
  ec83087_5791_1_2621 ec83087_5791_1_1219

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2914 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 956965944901293051583135748) ec83087_5791_1_372 (ec83087_5791_1_2781 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2916 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17763960) ec83087_5791_1_554 (ec83087_5791_1_2759 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2917 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2180764680584627599501775473256350867788480) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2180764680584627599501775473256350867788480) ec83087_5791_1_425) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2180764680584627599501775473256350867788480) ec83087_5791_1_425 ec83087_5791_1_1289 (ec83087_5791_1_2338 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2920 :
    Nat :=
  ec83087_5791_1_28 ec83087_5791_1_2874

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2924 :
    Nat :=
  ec83087_5791_1_28 ec83087_5791_1_2875

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2929 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 179753369602640) ec83087_5791_1_637 (ec83087_5791_1_2768 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2936 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (m : Nat) ↦ ec83087_5791_1_869 (ec83087_5791_1_2774 m)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2940 :
    Nat :=
  ec83087_5791_1_2343 ec83087_5791_1_1558

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2941 :
    Nat :=
  ec83087_5791_1_2569 ec83087_5791_1_1300

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2942 :
    Nat :=
  ec83087_5791_1_2349 ec83087_5791_1_1562

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2946 :
    Nat :=
  ec83087_5791_1_2568 ec83087_5791_1_1288

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2948 :
    Nat :=
  ec83087_5791_1_1975 ec83087_5791_1_1890

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2949 :
    Nat :=
  ec83087_5791_1_2621 ec83087_5791_1_1253

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2950 :
    Nat :=
  ec83087_5791_1_2571 ec83087_5791_1_1288

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2952 :
    Nat :=
  Nat.add ec83087_5791_1_1979 ec83087_5791_1_1854

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2955 :
    Nat :=
  ec83087_5791_1_2570 ec83087_5791_1_1300

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2956 :
    Nat :=
  ec83087_5791_1_2608 ec83087_5791_1_1253

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2957 :
    Nat :=
  ec83087_5791_1_1973 ec83087_5791_1_1890

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2963 :
    Nat :=
  ec83087_5791_1_2342 ec83087_5791_1_1567

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2964 :
    Nat :=
  ec83087_5791_1_2346 ec83087_5791_1_1562

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2966 :
    Nat :=
  ec83087_5791_1_2340 ec83087_5791_1_1558

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2968 :
    Nat :=
  ec83087_5791_1_2339 ec83087_5791_1_1567

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2969 :
    Nat → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) ec83087_5791_1_212) :=
  fun (m : Nat) (t : Int) ↦ ec83087_5791_1_402 (ec83087_5791_1_1876 m t) (ec83087_5791_1_1885 m)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2970 :
    Nat :=
  ec83087_5791_1_2342 ec83087_5791_1_1586

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2971 :
    Nat → Nat → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7986198781437845230728071599436872923200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7986198781437845230728071599436872923200) (nat_lit 1)) :=
  fun (m ν : Nat) (t : Int) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7986198781437845230728071599436872923200) (nat_lit 1) (ec83087_5791_1_2884 m ν t) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 7986198781437845230728071599436872923200))

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2972 :
    Nat → Nat → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 99827484767973065384100894992936468524) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 99827484767973065384100894992936468524) (nat_lit 1)) :=
  fun (m ν : Nat) (t : Int) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 99827484767973065384100894992936468524) (nat_lit 1) (ec83087_5791_1_2884 m ν t) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 99827484767973065384100894992936468524))

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2973 :
    Nat :=
  ec83087_5791_1_2340 ec83087_5791_1_1588

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2974 :
    Nat :=
  ec83087_5791_1_2570 ec83087_5791_1_1334

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2975 :
    Nat :=
  ec83087_5791_1_2568 ec83087_5791_1_1364

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2976 :
    Nat :=
  ec83087_5791_1_2339 ec83087_5791_1_1586

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2977 :
    Nat :=
  ec83087_5791_1_2349 ec83087_5791_1_1602

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2978 :
    Nat → Nat → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) (nat_lit 1)) :=
  fun (m ν : Nat) (t : Int) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 28) (nat_lit 1) (ec83087_5791_1_2884 m ν t) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 28))

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2979 :
    Nat :=
  ec83087_5791_1_2608 ec83087_5791_1_1290

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2980 :
    Nat :=
  ec83087_5791_1_2571 ec83087_5791_1_1364

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2981 :
    Nat :=
  Nat.add ec83087_5791_1_1959 ec83087_5791_1_1962

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2982 :
    Nat :=
  Nat.add ec83087_5791_1_1896 ec83087_5791_1_1993

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2983 :
    Nat :=
  ec83087_5791_1_2569 ec83087_5791_1_1334

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2984 :
    Nat :=
  ec83087_5791_1_2343 ec83087_5791_1_1588

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2985 :
    Nat :=
  ec83087_5791_1_2621 ec83087_5791_1_1290

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2986 :
    Nat :=
  ec83087_5791_1_2346 ec83087_5791_1_1602

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2987 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec83087_5791_1_72) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5791_1_246 (ec83087_5791_1_2035 p) (ec83087_5791_1_1801 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2988 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 32767)) ec83087_5791_1_2952

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2989 :
    Nat → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec83087_5791_1_172) :=
  fun (m : Nat) (t : Int) ↦ ec83087_5791_1_317 (ec83087_5791_1_457 t) (ec83087_5791_1_2753 m t)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2990 :
    Nat → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) ec83087_5791_1_241) :=
  fun (m : Nat) (t : Int) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24) ec83087_5791_1_241 (ec83087_5791_1_457 t) (ec83087_5791_1_2767 m t)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2991 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6338253001141147008514342539257448800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6338253001141147008514342539257448800) ec83087_5791_1_399) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6338253001141147008514342539257448800) ec83087_5791_1_399 ec83087_5791_1_1289 (ec83087_5791_1_2426 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2992 :
    Nat :=
  ec83087_5791_1_2621 ec83087_5791_1_1369

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2993 :
    Nat :=
  ec83087_5791_1_2569 ec83087_5791_1_1424

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2994 :
    Nat :=
  ec83087_5791_1_2570 ec83087_5791_1_1424

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2995 :
    Nat :=
  Nat.add ec83087_5791_1_1981 ec83087_5791_1_1936

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2996 :
    Nat :=
  Nat.add ec83087_5791_1_2072 ec83087_5791_1_1878

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2997 :
    Nat :=
  ec83087_5791_1_2340 ec83087_5791_1_1636

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2998 :
    Nat :=
  Nat.add ec83087_5791_1_1908 ec83087_5791_1_2037

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2999 :
    Nat :=
  ec83087_5791_1_2349 ec83087_5791_1_1639

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3000 :
    Nat :=
  ec83087_5791_1_2339 ec83087_5791_1_1649

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3001 :
    Nat :=
  ec83087_5791_1_2342 ec83087_5791_1_1649

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3002 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 98085409592356419987663645644701443563950080) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 98085409592356419987663645644701443563950080) ec83087_5791_1_224) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 98085409592356419987663645644701443563950080) ec83087_5791_1_224 ec83087_5791_1_1289 (ec83087_5791_1_2504 p m ν ℓ)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3003 :
    Nat :=
  ec83087_5791_1_2343 ec83087_5791_1_1636

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3004 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 98085409592356419987663645644696289603194880) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 98085409592356419987663645644696289603194880) ec83087_5791_1_178) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 98085409592356419987663645644696289603194880) ec83087_5791_1_178 ec83087_5791_1_1289 (ec83087_5791_1_2519 p m ν ℓ)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3005 :
    Nat :=
  ec83087_5791_1_2346 ec83087_5791_1_1639

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3006 :
    Nat :=
  ec83087_5791_1_2571 ec83087_5791_1_1412

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3007 :
    Nat :=
  ec83087_5791_1_2568 ec83087_5791_1_1412

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3008 :
    Nat :=
  ec83087_5791_1_2608 ec83087_5791_1_1369

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3009 :
    Nat :=
  ec83087_5791_1_130 ec83087_5791_1_2981

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3010 :
    Nat → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (m : Nat) (t : Int) ↦ ec83087_5791_1_557 (ec83087_5791_1_2870 m t)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3014 :
    Nat :=
  ec83087_5791_1_139 ec83087_5791_1_2982

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3016 :
    Nat :=
  ec83087_5791_1_2346 ec83087_5791_1_1659

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3017 :
    Nat :=
  Nat.add ec83087_5791_1_1945 ec83087_5791_1_2041

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3019 :
    Nat :=
  Nat.add ec83087_5791_1_1961 ec83087_5791_1_2025

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3020 :
    Nat :=
  Nat.mul (nat_lit 2) ec83087_5791_1_3006

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3021 :
    Nat :=
  ec83087_5791_1_2343 ec83087_5791_1_1682

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3023 :
    Nat :=
  Nat.mul (nat_lit 2) ec83087_5791_1_2994

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3024 :
    Nat :=
  ec83087_5791_1_2349 ec83087_5791_1_1659

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3025 :
    Nat :=
  ec83087_5791_1_2621 ec83087_5791_1_1426

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3026 :
    Nat :=
  ec83087_5791_1_2568 ec83087_5791_1_1456

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3027 :
    Nat :=
  ec83087_5791_1_2569 ec83087_5791_1_1444

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3029 :
    Nat :=
  ec83087_5791_1_2571 ec83087_5791_1_1456

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3030 :
    Nat :=
  ec83087_5791_1_2342 ec83087_5791_1_1670

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3031 :
    Nat :=
  ec83087_5791_1_2339 ec83087_5791_1_1670

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3032 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 72535551390487039327510462464120) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 72535551390487039327510462464120) ec83087_5791_1_229) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 72535551390487039327510462464120) ec83087_5791_1_229 (ec83087_5791_1_2184 p m ν ℓ) ec83087_5791_1_1667

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3034 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 72535551390487039327510462464200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 72535551390487039327510462464200) ec83087_5791_1_232) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 72535551390487039327510462464200) ec83087_5791_1_232 (ec83087_5791_1_2184 p m ν ℓ) ec83087_5791_1_1656

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3036 :
    Nat :=
  ec83087_5791_1_2570 ec83087_5791_1_1444

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3037 :
    Nat :=
  ec83087_5791_1_2340 ec83087_5791_1_1682

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3038 :
    Nat :=
  ec83087_5791_1_2608 ec83087_5791_1_1426

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3039 :
    Nat :=
  Nat.add ec83087_5791_1_1940 ec83087_5791_1_2027

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3046 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7253555139048703932751046246412) ec83087_5791_1_651 (ec83087_5791_1_2877 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3051 :
    Nat :=
  ec83087_5791_1_139 ec83087_5791_1_2995

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3053 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 14602141493244828057612) ec83087_5791_1_568 (ec83087_5791_1_2872 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3054 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5791_1_557 (ec83087_5791_1_2898 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3057 :
    Nat :=
  ec83087_5791_1_2571 ec83087_5791_1_1497

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3058 :
    Nat :=
  ec83087_5791_1_2339 ec83087_5791_1_1724

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3059 :
    Nat :=
  ec83087_5791_1_2349 ec83087_5791_1_1712

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3060 :
    Nat :=
  Nat.add ec83087_5791_1_1948 ec83087_5791_1_2092

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3061 :
    Nat :=
  ec83087_5791_1_2343 ec83087_5791_1_1730

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3062 :
    Nat :=
  ec83087_5791_1_2621 ec83087_5791_1_1463

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3063 :
    Nat :=
  ec83087_5791_1_2608 ec83087_5791_1_1463

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3065 :
    Nat :=
  ec83087_5791_1_2340 ec83087_5791_1_1730

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3067 :
    Nat :=
  Nat.mul (nat_lit 256) ec83087_5791_1_3026

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3069 :
    Nat :=
  Nat.add ec83087_5791_1_1966 ec83087_5791_1_2094

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3070 :
    Nat :=
  ec83087_5791_1_2569 ec83087_5791_1_1510

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3071 :
    Nat :=
  ec83087_5791_1_2570 ec83087_5791_1_1510

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3072 :
    Nat :=
  ec83087_5791_1_2342 ec83087_5791_1_1724

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3074 :
    Nat :=
  Nat.mul (nat_lit 256) ec83087_5791_1_3027

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3077 :
    Nat :=
  Nat.add ec83087_5791_1_1933 ec83087_5791_1_2060

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3078 :
    Nat :=
  ec83087_5791_1_2346 ec83087_5791_1_1712

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3079 :
    Nat :=
  ec83087_5791_1_2568 ec83087_5791_1_1497

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3081 :
    Nat :=
  ec83087_5791_1_2568 ec83087_5791_1_1566

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3082 :
    Nat :=
  ec83087_5791_1_2608 ec83087_5791_1_1507

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3083 :
    Nat :=
  Nat.add ec83087_5791_1_2056 ec83087_5791_1_1995

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3084 :
    Nat :=
  ec83087_5791_1_2346 ec83087_5791_1_1765

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3085 :
    Nat :=
  ec83087_5791_1_2569 ec83087_5791_1_1547

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3086 :
    Nat :=
  Nat.add ec83087_5791_1_2058 ec83087_5791_1_1976

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3087 :
    Nat :=
  ec83087_5791_1_2339 ec83087_5791_1_1773

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3088 :
    Nat :=
  Nat.add ec83087_5791_1_2073 ec83087_5791_1_1982

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3089 :
    Nat :=
  ec83087_5791_1_2340 ec83087_5791_1_1770

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3090 :
    Nat :=
  ec83087_5791_1_2349 ec83087_5791_1_1765

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3091 :
    Nat :=
  ec83087_5791_1_2342 ec83087_5791_1_1773

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3092 :
    Nat :=
  Nat.add ec83087_5791_1_2078 ec83087_5791_1_2009

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3093 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_5791_1_1972 p) (ec83087_5791_1_2103 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3094 :
    Nat :=
  ec83087_5791_1_2570 ec83087_5791_1_1547

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3095 :
    Nat :=
  ec83087_5791_1_2571 ec83087_5791_1_1566

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3096 :
    Nat :=
  ec83087_5791_1_2343 ec83087_5791_1_1770

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3097 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5791_1_420 (ec83087_5791_1_2987 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3100 :
    Nat :=
  Nat.add ec83087_5791_1_2188 ec83087_5791_1_1904

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3101 :
    Nat :=
  ec83087_5791_1_2621 ec83087_5791_1_1507

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3102 :
    Nat :=
  ec83087_5791_1_120 ec83087_5791_1_3077

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3104 :
    Nat :=
  ec83087_5791_1_30 ec83087_5791_1_3069

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3105 :
    Nat :=
  ec83087_5791_1_131 ec83087_5791_1_3060

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3106 :
    Nat :=
  Nat.mul (nat_lit 150) ec83087_5791_1_3089

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3107 :
    Nat → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (m : Nat) (t : Int) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 24) ec83087_5791_1_424 (ec83087_5791_1_2990 m t)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3109 :
    Nat :=
  Nat.mul (nat_lit 80) ec83087_5791_1_3096

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3111 :
    Nat :=
  Nat.add ec83087_5791_1_2213 ec83087_5791_1_1958

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3112 :
    Nat :=
  Nat.add ec83087_5791_1_2207 ec83087_5791_1_1931

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3113 :
    Nat :=
  Nat.mul (nat_lit 1000) ec83087_5791_1_3091

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3116 :
    Nat :=
  Nat.mul (nat_lit 150) ec83087_5791_1_3091

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3117 :
    Nat :=
  ec83087_5791_1_2349 ec83087_5791_1_1820

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3118 :
    Nat :=
  ec83087_5791_1_2342 ec83087_5791_1_1829

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3119 :
    Nat :=
  Nat.add ec83087_5791_1_2040 ec83087_5791_1_2070

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3120 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5791_1_393 (ec83087_5791_1_1921 p) (ec83087_5791_1_2048 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3121 :
    Nat :=
  ec83087_5791_1_2570 ec83087_5791_1_1594

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3123 :
    Nat :=
  ec83087_5791_1_2346 ec83087_5791_1_1820

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3124 :
    Nat :=
  ec83087_5791_1_2569 ec83087_5791_1_1594

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3125 :
    Nat :=
  Nat.mul (nat_lit 150) ec83087_5791_1_3084

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3126 :
    Nat :=
  Nat.mul (nat_lit 80) ec83087_5791_1_3090

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3127 :
    Nat :=
  Nat.add ec83087_5791_1_1879 ec83087_5791_1_2252

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3128 :
    Nat :=
  ec83087_5791_1_2608 ec83087_5791_1_1551

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3131 :
    Nat :=
  ec83087_5791_1_2339 ec83087_5791_1_1829

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3132 :
    Nat :=
  ec83087_5791_1_2340 ec83087_5791_1_1827

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3134 :
    Nat → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (m : Nat) (t : Int) ↦ ec83087_5791_1_557 (ec83087_5791_1_2989 m t)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3135 :
    Nat :=
  Nat.add ec83087_5791_1_2196 ec83087_5791_1_1952

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3136 :
    Nat :=
  ec83087_5791_1_2343 ec83087_5791_1_1827

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3137 :
    Nat :=
  Nat.mul (nat_lit 20) ec83087_5791_1_3096

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3138 :
    Nat :=
  ec83087_5791_1_2568 ec83087_5791_1_1600

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3140 :
    Nat :=
  ec83087_5791_1_2621 ec83087_5791_1_1551

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3141 :
    Nat :=
  ec83087_5791_1_2571 ec83087_5791_1_1600

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3142 :
    Nat → Nat → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 99827484767973065384100894992936468524) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 99827484767973065384100894992936468524) ec83087_5791_1_42) :=
  fun (m ν : Nat) (t : Int) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 99827484767973065384100894992936468524) ec83087_5791_1_42 ec83087_5791_1_280 (ec83087_5791_1_2972 m ν t)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3144 :
    Nat :=
  ec83087_5791_1_30 ec83087_5791_1_3092

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3145 :
    Nat :=
  ec83087_5791_1_96 ec83087_5791_1_3086

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3146 :
    Nat :=
  ec83087_5791_1_131 ec83087_5791_1_3088

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3147 :
    Nat :=
  Nat.add ec83087_5791_1_1652 ec83087_5791_1_2491

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3148 :
    Nat → Nat → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7986198781437845230728071599436872923200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7986198781437845230728071599436872923200) ec83087_5791_1_52) :=
  fun (m ν : Nat) (t : Int) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7986198781437845230728071599436872923200) ec83087_5791_1_52 ec83087_5791_1_280 (ec83087_5791_1_2971 m ν t)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3150 :
    Nat :=
  ec83087_5791_1_120 ec83087_5791_1_3083

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3152 :
    Nat :=
  ec83087_5791_1_2346 ec83087_5791_1_1880

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3153 :
    Nat :=
  ec83087_5791_1_2340 ec83087_5791_1_1862

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3154 :
    Nat :=
  Nat.mul (nat_lit 65536) ec83087_5791_1_3140

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3155 :
    Nat :=
  ec83087_5791_1_2342 ec83087_5791_1_1872

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3156 :
    Nat :=
  Nat.add ec83087_5791_1_2228 ec83087_5791_1_1956

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3157 :
    Nat :=
  ec83087_5791_1_2343 ec83087_5791_1_1862

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3158 :
    Nat :=
  ec83087_5791_1_2608 ec83087_5791_1_1584

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3159 :
    Nat :=
  ec83087_5791_1_2569 ec83087_5791_1_1619

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3160 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 956965944901293051578679332) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 956965944901293051578679332) ec83087_5791_1_252) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 956965944901293051578679332) ec83087_5791_1_252 (ec83087_5791_1_1534 p) (ec83087_5791_1_2508 p m ν ℓ)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3161 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 956965944901293051578679308) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 956965944901293051578679308) ec83087_5791_1_186) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 956965944901293051578679308) ec83087_5791_1_186 (ec83087_5791_1_1534 p) (ec83087_5791_1_2524 p m ν ℓ)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3162 :
    Nat :=
  ec83087_5791_1_2570 ec83087_5791_1_1619

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3163 :
    Nat :=
  ec83087_5791_1_2571 ec83087_5791_1_1624

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3164 :
    Nat :=
  ec83087_5791_1_2339 ec83087_5791_1_1872

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3165 :
    Nat :=
  ec83087_5791_1_2349 ec83087_5791_1_1880

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3166 :
    Nat :=
  ec83087_5791_1_2568 ec83087_5791_1_1624

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3167 :
    Nat :=
  Nat.add ec83087_5791_1_2243 ec83087_5791_1_1949

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3168 :
    Nat :=
  Nat.add ec83087_5791_1_2225 ec83087_5791_1_1935

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3169 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_5791_1_3120 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3170 :
    Nat :=
  ec83087_5791_1_2621 ec83087_5791_1_1584

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3171 :
    Nat :=
  ec83087_5791_1_4 ec83087_5791_1_3119

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3172 :
    Nat :=
  ec83087_5791_1_28 ec83087_5791_1_3127

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3173 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 262143)) ec83087_5791_1_3112

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3174 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 2097151)) ec83087_5791_1_3111

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3175 :
    Nat :=
  ec83087_5791_1_69 ec83087_5791_1_3135

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3177 :
    Nat :=
  Nat.mul (nat_lit 2) ec83087_5791_1_3170

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3178 :
    Nat :=
  ec83087_5791_1_2340 ec83087_5791_1_1905

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3179 :
    Nat :=
  ec83087_5791_1_2342 ec83087_5791_1_1893

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3180 :
    Nat :=
  ec83087_5791_1_2571 ec83087_5791_1_1657

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3181 :
    Nat :=
  ec83087_5791_1_2346 ec83087_5791_1_1891

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3182 :
    Nat :=
  ec83087_5791_1_2339 ec83087_5791_1_1893

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3183 :
    Nat :=
  ec83087_5791_1_2343 ec83087_5791_1_1905

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3184 :
    Nat :=
  ec83087_5791_1_2608 ec83087_5791_1_1642

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3185 :
    Nat :=
  ec83087_5791_1_2570 ec83087_5791_1_1680

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3186 :
    Nat :=
  Nat.mul (nat_lit 3) ec83087_5791_1_3155

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3187 :
    Nat :=
  ec83087_5791_1_2621 ec83087_5791_1_1642

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3188 :
    Nat :=
  ec83087_5791_1_2568 ec83087_5791_1_1657

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3189 :
    Nat :=
  ec83087_5791_1_2569 ec83087_5791_1_1680

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3190 :
    Nat :=
  ec83087_5791_1_2349 ec83087_5791_1_1891

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3191 :
    Nat :=
  Nat.add ec83087_5791_1_2006 ec83087_5791_1_2233

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3192 :
    Nat :=
  Nat.add ec83087_5791_1_2088 ec83087_5791_1_2115

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3193 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2180764680584627599501775473256350867788480) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2180764680584627599501775473256350867788480) ec83087_5791_1_612) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2180764680584627599501775473256350867788480) ec83087_5791_1_612 (ec83087_5791_1_410 p) (ec83087_5791_1_2917 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3194 :
    Nat :=
  Nat.add ec83087_5791_1_1957 ec83087_5791_1_2300

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3195 :
    Nat :=
  ec83087_5791_1_2349 ec83087_5791_1_1960

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3196 :
    Nat :=
  ec83087_5791_1_2571 ec83087_5791_1_1723

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3197 :
    Nat :=
  ec83087_5791_1_2569 ec83087_5791_1_1717

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3198 :
    Nat :=
  ec83087_5791_1_2568 ec83087_5791_1_1723

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3199 :
    Nat :=
  ec83087_5791_1_2608 ec83087_5791_1_1664

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3200 :
    Nat :=
  ec83087_5791_1_2621 ec83087_5791_1_1664

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3201 :
    Nat → Nat → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 72535551390487039327510462464280) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 72535551390487039327510462464280) ec83087_5791_1_211) :=
  fun (m ν : Nat) (t : Int) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 72535551390487039327510462464280) ec83087_5791_1_211 (ec83087_5791_1_2462 m ν t) ec83087_5791_1_1671

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3202 :
    Nat :=
  ec83087_5791_1_2340 ec83087_5791_1_1932

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3203 :
    Nat → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) ec83087_5791_1_417) :=
  fun (m : Nat) (t : Int) ↦ ec83087_5791_1_687 (ec83087_5791_1_457 t) (ec83087_5791_1_2969 m t)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3204 :
    Nat :=
  ec83087_5791_1_2570 ec83087_5791_1_1717

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3205 :
    Nat :=
  Nat.add ec83087_5791_1_2511 ec83087_5791_1_1759

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3206 :
    Nat :=
  ec83087_5791_1_2346 ec83087_5791_1_1960

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3207 :
    Nat :=
  Nat.add ec83087_5791_1_2197 ec83087_5791_1_2084

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3208 :
    Nat :=
  ec83087_5791_1_2343 ec83087_5791_1_1932

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3209 :
    Nat :=
  Nat.mul (nat_lit 2) ec83087_5791_1_3184

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3210 :
    Nat :=
  ec83087_5791_1_2342 ec83087_5791_1_1946

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3211 :
    Nat :=
  Nat.add ec83087_5791_1_2093 ec83087_5791_1_2200

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3212 :
    Nat :=
  ec83087_5791_1_2339 ec83087_5791_1_1946

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3213 :
    Nat :=
  ec83087_5791_1_96 ec83087_5791_1_3191

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3214 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5791_1_86 (ec83087_5791_1_3169 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3215 :
    Nat :=
  ec83087_5791_1_4 ec83087_5791_1_3192

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3217 :
    Nat :=
  ec83087_5791_1_2568 ec83087_5791_1_1774

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3219 :
    Nat :=
  ec83087_5791_1_2342 ec83087_5791_1_1997

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3220 :
    Nat :=
  Nat.add ec83087_5791_1_2458 ec83087_5791_1_1878

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3221 :
    Nat :=
  ec83087_5791_1_2570 ec83087_5791_1_1776

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3223 :
    Nat :=
  ec83087_5791_1_2349 ec83087_5791_1_1977

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3225 :
    Nat :=
  ec83087_5791_1_2608 ec83087_5791_1_1722

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3226 :
    Nat :=
  ec83087_5791_1_2569 ec83087_5791_1_1776

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3228 :
    Nat :=
  ec83087_5791_1_2571 ec83087_5791_1_1774

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3229 :
    Nat :=
  Nat.add ec83087_5791_1_2059 ec83087_5791_1_2238

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3230 :
    Nat :=
  Nat.mul (nat_lit 256) ec83087_5791_1_3200

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3231 :
    Nat :=
  ec83087_5791_1_2346 ec83087_5791_1_1977

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3232 :
    Nat :=
  ec83087_5791_1_2340 ec83087_5791_1_1999

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3234 :
    Nat :=
  ec83087_5791_1_2339 ec83087_5791_1_1997

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3235 :
    Nat :=
  ec83087_5791_1_2343 ec83087_5791_1_1999

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3236 :
    Nat :=
  ec83087_5791_1_2621 ec83087_5791_1_1722

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3237 :
    Nat :=
  ec83087_5791_1_40 ec83087_5791_1_3207

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3238 :
    Nat :=
  ec83087_5791_1_139 ec83087_5791_1_3194

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3239 :
    Nat :=
  Nat.add ec83087_5791_1_2244 ec83087_5791_1_2161

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3240 :
    Nat :=
  ec83087_5791_1_2621 ec83087_5791_1_1777

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3241 :
    Nat :=
  ec83087_5791_1_2346 ec83087_5791_1_2030

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3242 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 23768448754279301208141808232672993280) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23768448754279301208141808232672993280) ec83087_5791_1_593) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 23768448754279301208141808232672993280) ec83087_5791_1_593 (ec83087_5791_1_1381 p) (ec83087_5791_1_2748 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3243 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) ec83087_5791_1_31) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5791_1_180 (ec83087_5791_1_2035 p) (ec83087_5791_1_2236 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3244 :
    Nat :=
  ec83087_5791_1_2339 ec83087_5791_1_2036

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3245 :
    Nat :=
  Nat.add ec83087_5791_1_1983 ec83087_5791_1_2371

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3246 :
    Nat :=
  Nat.add ec83087_5791_1_1988 ec83087_5791_1_2363

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3247 :
    Nat :=
  ec83087_5791_1_2571 ec83087_5791_1_1824

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3248 :
    Nat :=
  Nat.mul (nat_lit 256) ec83087_5791_1_3219

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3249 :
    Nat :=
  ec83087_5791_1_2343 ec83087_5791_1_2020

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3250 :
    Nat :=
  ec83087_5791_1_2349 ec83087_5791_1_2030

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3251 :
    Nat :=
  Nat.add ec83087_5791_1_2000 ec83087_5791_1_2378

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3252 :
    Nat :=
  ec83087_5791_1_2568 ec83087_5791_1_1824

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3253 :
    Nat :=
  ec83087_5791_1_2608 ec83087_5791_1_1777

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3254 :
    Nat :=
  ec83087_5791_1_2342 ec83087_5791_1_2036

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3255 :
    Nat :=
  ec83087_5791_1_2340 ec83087_5791_1_2020

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3256 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2180688621548613905737599514169592395304960) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2180688621548613905737599514169592395304960) ec83087_5791_1_616) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2180688621548613905737599514169592395304960) ec83087_5791_1_616 (ec83087_5791_1_1381 p) (ec83087_5791_1_2750 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3257 :
    Nat :=
  ec83087_5791_1_2570 ec83087_5791_1_1815

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3258 :
    Nat :=
  ec83087_5791_1_2569 ec83087_5791_1_1815

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3260 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 155768910509734579711761634688923248623656) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 155768910509734579711761634688923248623656) ec83087_5791_1_204) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 155768910509734579711761634688923248623656) ec83087_5791_1_204 (ec83087_5791_1_1805 p m ν ℓ) (ec83087_5791_1_2467 p m ν ℓ)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3261 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7839465020631392678532536598536) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7839465020631392678532536598536) ec83087_5791_1_219) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7839465020631392678532536598536) ec83087_5791_1_219 (ec83087_5791_1_1805 p m ν ℓ) (ec83087_5791_1_2429 p m ν ℓ)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3262 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 31357860082525570714130158977032) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 31357860082525570714130158977032) ec83087_5791_1_181) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 31357860082525570714130158977032) ec83087_5791_1_181 (ec83087_5791_1_1805 p m ν ℓ) (ec83087_5791_1_2435 p m ν ℓ)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3266 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 956965944901293051578679308) ec83087_5791_1_346 (ec83087_5791_1_3161 p m ν ℓ)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3267 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec83087_5791_1_172) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5791_1_317 (ec83087_5791_1_1805 p m ν ℓ) (ec83087_5791_1_2430 p m ν ℓ)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3269 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 956965944901293051578679332) ec83087_5791_1_365 (ec83087_5791_1_3160 p m ν ℓ)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3270 :
    Nat :=
  ec83087_5791_1_30 ec83087_5791_1_3229

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3271 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 155768910509734579711761634688802989539368) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 155768910509734579711761634688802989539368) ec83087_5791_1_206) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 155768910509734579711761634688802989539368) ec83087_5791_1_206 (ec83087_5791_1_1805 p m ν ℓ) (ec83087_5791_1_2473 p m ν ℓ)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3272 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec83087_5791_1_199) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5791_1_331 (ec83087_5791_1_1805 p m ν ℓ) (ec83087_5791_1_2469 p m ν ℓ)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3276 :
    Nat :=
  ec83087_5791_1_2340 ec83087_5791_1_2090

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3277 :
    Nat :=
  ec83087_5791_1_2342 ec83087_5791_1_2085

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3278 :
    Nat :=
  ec83087_5791_1_2621 ec83087_5791_1_1828

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3279 :
    Nat :=
  ec83087_5791_1_2568 ec83087_5791_1_1868

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3280 :
    Nat :=
  Nat.add ec83087_5791_1_2258 ec83087_5791_1_2136

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3281 :
    Nat :=
  ec83087_5791_1_2608 ec83087_5791_1_1828

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3282 :
    Nat :=
  ec83087_5791_1_2346 ec83087_5791_1_2067

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3283 :
    Nat :=
  Nat.add ec83087_5791_1_2222 ec83087_5791_1_2218

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3284 :
    Nat :=
  ec83087_5791_1_2569 ec83087_5791_1_1869

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3285 :
    Nat :=
  ec83087_5791_1_2349 ec83087_5791_1_2067

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3286 :
    Nat :=
  Nat.add ec83087_5791_1_2234 ec83087_5791_1_2186

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3289 :
    Nat :=
  Nat.add ec83087_5791_1_2232 ec83087_5791_1_2216

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3290 :
    Nat :=
  ec83087_5791_1_2339 ec83087_5791_1_2085

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3291 :
    Nat :=
  Nat.add ec83087_5791_1_1856 ec83087_5791_1_2567

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3292 :
    Nat :=
  Nat.add ec83087_5791_1_2322 ec83087_5791_1_2082

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3293 :
    Nat :=
  ec83087_5791_1_2571 ec83087_5791_1_1868

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3294 :
    Nat :=
  ec83087_5791_1_2570 ec83087_5791_1_1869

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3295 :
    Nat :=
  ec83087_5791_1_2343 ec83087_5791_1_2090

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3297 :
    Nat :=
  ec83087_5791_1_30 ec83087_5791_1_3239

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3298 :
    Nat :=
  ec83087_5791_1_30 ec83087_5791_1_3246

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3300 :
    Nat :=
  ec83087_5791_1_120 ec83087_5791_1_3251

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3301 :
    Nat :=
  ec83087_5791_1_131 ec83087_5791_1_3245

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3302 :
    Nat :=
  ec83087_5791_1_2343 ec83087_5791_1_2127

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3303 :
    Nat :=
  ec83087_5791_1_2608 ec83087_5791_1_1866

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3304 :
    Nat :=
  ec83087_5791_1_2349 ec83087_5791_1_2118

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3306 :
    Nat :=
  Nat.mul (nat_lit 10) ec83087_5791_1_3290

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3307 :
    Nat :=
  ec83087_5791_1_2346 ec83087_5791_1_2118

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3308 :
    Nat :=
  Nat.add ec83087_5791_1_2089 ec83087_5791_1_2365

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3309 :
    Nat :=
  ec83087_5791_1_2569 ec83087_5791_1_1894

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3311 :
    Nat :=
  ec83087_5791_1_2339 ec83087_5791_1_2139

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3312 :
    Nat :=
  ec83087_5791_1_2340 ec83087_5791_1_2127

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3313 :
    Nat :=
  Nat.add ec83087_5791_1_2370 ec83087_5791_1_2074

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3314 :
    Nat :=
  ec83087_5791_1_2342 ec83087_5791_1_2139

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3315 :
    Nat :=
  ec83087_5791_1_2570 ec83087_5791_1_1894

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3316 :
    Nat :=
  ec83087_5791_1_2571 ec83087_5791_1_1897

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3317 :
    Nat :=
  ec83087_5791_1_2568 ec83087_5791_1_1897

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3318 :
    Nat :=
  ec83087_5791_1_2621 ec83087_5791_1_1866

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3319 :
    Nat :=
  ec83087_5791_1_65 ec83087_5791_1_3286

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3320 :
    Nat :=
  ec83087_5791_1_41 ec83087_5791_1_3289

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3321 :
    Nat :=
  ec83087_5791_1_83 ec83087_5791_1_3283

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3322 :
    Nat :=
  ec83087_5791_1_89 ec83087_5791_1_3291

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3323 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 235007)) ec83087_5791_1_3292

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3324 :
    Nat :=
  ec83087_5791_1_23 ec83087_5791_1_3280

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3325 :
    Nat :=
  Nat.mul (nat_lit 150) ec83087_5791_1_3317

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3326 :
    Nat :=
  ec83087_5791_1_2343 ec83087_5791_1_2187

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3327 :
    Nat :=
  Nat.mul (nat_lit 65536) ec83087_5791_1_3314

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3328 :
    Nat :=
  ec83087_5791_1_2621 ec83087_5791_1_1912

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3329 :
    Nat :=
  Nat.add ec83087_5791_1_2501 ec83087_5791_1_2008

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3330 :
    Nat :=
  Nat.mul (nat_lit 80) ec83087_5791_1_3316

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3331 :
    Nat :=
  ec83087_5791_1_2340 ec83087_5791_1_2187

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3332 :
    Nat :=
  ec83087_5791_1_2342 ec83087_5791_1_2185

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3333 :
    Nat :=
  Nat.add ec83087_5791_1_2121 ec83087_5791_1_2356

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3334 :
    Nat :=
  ec83087_5791_1_2608 ec83087_5791_1_1912

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3335 :
    Nat :=
  Nat.mul (nat_lit 1000) ec83087_5791_1_3309

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3336 :
    Nat :=
  ec83087_5791_1_2349 ec83087_5791_1_2204

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3337 :
    Nat :=
  ec83087_5791_1_2339 ec83087_5791_1_2185

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3338 :
    Nat :=
  Nat.add ec83087_5791_1_2324 ec83087_5791_1_2214

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3339 :
    Nat :=
  Nat.mul (nat_lit 150) ec83087_5791_1_3309

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3340 :
    Nat :=
  ec83087_5791_1_2568 ec83087_5791_1_1967

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3341 :
    Nat :=
  Nat.add ec83087_5791_1_2688 ec83087_5791_1_1825

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3342 :
    Nat :=
  ec83087_5791_1_2571 ec83087_5791_1_1967

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3343 :
    Nat :=
  ec83087_5791_1_2569 ec83087_5791_1_1964

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3344 :
    Nat :=
  ec83087_5791_1_2346 ec83087_5791_1_2204

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3345 :
    Nat :=
  Nat.add ec83087_5791_1_1901 ec83087_5791_1_2572

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3346 :
    Nat :=
  Nat.mul (nat_lit 1000) ec83087_5791_1_3317

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3347 :
    Nat :=
  Nat.mul (nat_lit 80) ec83087_5791_1_3315

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3348 :
    Nat :=
  ec83087_5791_1_2570 ec83087_5791_1_1964

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3356 :
    Nat → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (m : Nat) (t : Int) ↦ ec83087_5791_1_869 (ec83087_5791_1_3203 m t)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3357 :
    Nat :=
  ec83087_5791_1_40 ec83087_5791_1_3308

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3358 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5791_1_334 (ec83087_5791_1_3243 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3359 :
    Nat :=
  ec83087_5791_1_2342 ec83087_5791_1_2227

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3361 :
    Nat :=
  ec83087_5791_1_2569 ec83087_5791_1_1987

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3362 :
    Nat :=
  ec83087_5791_1_2571 ec83087_5791_1_1989

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3363 :
    Nat :=
  ec83087_5791_1_2570 ec83087_5791_1_1987

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3364 :
    Nat :=
  ec83087_5791_1_2349 ec83087_5791_1_2235

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3365 :
    Nat :=
  ec83087_5791_1_2568 ec83087_5791_1_1989

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3367 :
    Nat :=
  ec83087_5791_1_2340 ec83087_5791_1_2240

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3368 :
    Nat :=
  Nat.add ec83087_5791_1_2594 ec83087_5791_1_1935

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3369 :
    Nat :=
  Nat.add ec83087_5791_1_2595 ec83087_5791_1_1949

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3371 :
    Nat :=
  ec83087_5791_1_2346 ec83087_5791_1_2235

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3372 :
    Nat :=
  Nat.mul (nat_lit 2) ec83087_5791_1_3344

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3373 :
    Nat :=
  Nat.mul (nat_lit 2) ec83087_5791_1_3331

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3374 :
    Nat :=
  ec83087_5791_1_2343 ec83087_5791_1_2240

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3375 :
    Nat :=
  ec83087_5791_1_2339 ec83087_5791_1_2227

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3376 :
    Nat :=
  ec83087_5791_1_2608 ec83087_5791_1_1955

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3377 :
    Nat :=
  Nat.add ec83087_5791_1_2573 ec83087_5791_1_1956

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3378 :
    Nat :=
  ec83087_5791_1_2621 ec83087_5791_1_1955

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3379 :
    Nat :=
  ec83087_5791_1_91 ec83087_5791_1_3345

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3380 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 135291469823999)) ec83087_5791_1_3338

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3381 :
    Nat → Nat :=
  Nat.add ec83087_5791_1_3376

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3382 :
    Nat :=
  ec83087_5791_1_23 ec83087_5791_1_3333

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3383 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 12)) ec83087_5791_1_3341

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3386 :
    Nat :=
  ec83087_5791_1_2349 ec83087_5791_1_2267

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3388 :
    Nat :=
  ec83087_5791_1_2571 ec83087_5791_1_2038

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3391 :
    Nat :=
  Nat.add ec83087_5791_1_2565 ec83087_5791_1_2031

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3392 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5791_1_557 (ec83087_5791_1_3267 p m ν ℓ)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3393 :
    Nat :=
  Nat.mul (nat_lit 100) ec83087_5791_1_3362

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3394 :
    Nat :=
  Nat.mul (nat_lit 3) ec83087_5791_1_3365

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3401 :
    Nat :=
  ec83087_5791_1_2340 ec83087_5791_1_2266

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3403 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 155768910509734579711761634688923248623656) ec83087_5791_1_386 (ec83087_5791_1_3260 p m ν ℓ)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3404 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 31357860082525570714130158977032) ec83087_5791_1_373 (ec83087_5791_1_3262 p m ν ℓ)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3405 :
    Nat :=
  ec83087_5791_1_2339 ec83087_5791_1_2259

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3408 :
    Nat :=
  ec83087_5791_1_2343 ec83087_5791_1_2266

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3411 :
    Nat :=
  Nat.add ec83087_5791_1_1951 ec83087_5791_1_2667

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3413 :
    Nat :=
  ec83087_5791_1_2608 ec83087_5791_1_1980

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3416 :
    Nat :=
  Nat.mul (nat_lit 100) ec83087_5791_1_3363

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3418 :
    Nat :=
  Nat.add ec83087_5791_1_2364 ec83087_5791_1_2242

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3419 :
    Nat :=
  Nat.add ec83087_5791_1_2189 ec83087_5791_1_2388

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3420 :
    Nat :=
  ec83087_5791_1_2621 ec83087_5791_1_1980

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3421 :
    Nat :=
  Nat.add ec83087_5791_1_2202 ec83087_5791_1_2408

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3423 :
    Nat :=
  Nat.add ec83087_5791_1_2209 ec83087_5791_1_2416

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3424 :
    Nat :=
  ec83087_5791_1_2346 ec83087_5791_1_2267

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3425 :
    Nat :=
  Nat.add ec83087_5791_1_1950 ec83087_5791_1_2674

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3426 :
    Nat :=
  ec83087_5791_1_2342 ec83087_5791_1_2259

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3428 :
    Nat :=
  ec83087_5791_1_2569 ec83087_5791_1_2029

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3429 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5791_1_581 (ec83087_5791_1_3272 p m ν ℓ)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3431 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 155768910509734579711761634688802989539368) ec83087_5791_1_406 (ec83087_5791_1_3271 p m ν ℓ)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3433 :
    Nat :=
  Nat.mul (nat_lit 3) ec83087_5791_1_3361

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3434 :
    Nat :=
  Nat.add ec83087_5791_1_1954 ec83087_5791_1_2637

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3436 :
    Nat :=
  ec83087_5791_1_2570 ec83087_5791_1_2029

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3437 :
    Nat :=
  ec83087_5791_1_2568 ec83087_5791_1_2038

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3438 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7839465020631392678532536598536) ec83087_5791_1_383 (ec83087_5791_1_3261 p m ν ℓ)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3445 :
    Nat :=
  Nat.add ec83087_5791_1_2122 ec83087_5791_1_2492

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3446 :
    Nat :=
  ec83087_5791_1_2608 ec83087_5791_1_2034

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3447 :
    Nat :=
  ec83087_5791_1_2621 ec83087_5791_1_2034

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3448 :
    Nat :=
  Nat.add ec83087_5791_1_2761 ec83087_5791_1_1874

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3449 :
    Nat :=
  ec83087_5791_1_2568 ec83087_5791_1_2086

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3450 :
    Nat :=
  ec83087_5791_1_2571 ec83087_5791_1_2086

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3451 :
    Nat :=
  ec83087_5791_1_2569 ec83087_5791_1_2075

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3452 :
    Nat :=
  Nat.add ec83087_5791_1_2776 ec83087_5791_1_1873

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3453 :
    Nat :=
  Nat.add ec83087_5791_1_2762 ec83087_5791_1_1882

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3454 :
    Nat :=
  ec83087_5791_1_2570 ec83087_5791_1_2075

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3455 :
    Nat :=
  ec83087_5791_1_26 ec83087_5791_1_3425

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3456 :
    Nat :=
  ec83087_5791_1_65 ec83087_5791_1_3421

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3457 :
    Nat :=
  ec83087_5791_1_26 ec83087_5791_1_3411

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3458 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 40587440947199)) ec83087_5791_1_3418

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3459 :
    Nat :=
  ec83087_5791_1_83 ec83087_5791_1_3423

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3460 :
    Nat :=
  ec83087_5791_1_102 ec83087_5791_1_3434

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3461 :
    Nat :=
  ec83087_5791_1_10 ec83087_5791_1_3391

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3462 :
    Nat :=
  ec83087_5791_1_41 ec83087_5791_1_3419

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3463 :
    Nat :=
  ec83087_5791_1_2569 ec83087_5791_1_2107

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3464 :
    Nat :=
  Nat.mul (nat_lit 150) ec83087_5791_1_3447

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3465 :
    Nat :=
  Nat.add ec83087_5791_1_2412 ec83087_5791_1_2284

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3466 :
    Nat :=
  Nat.add ec83087_5791_1_2417 ec83087_5791_1_2270

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3467 :
    Nat :=
  Nat.mul (nat_lit 80) ec83087_5791_1_3446

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3468 :
    Nat :=
  Nat.add ec83087_5791_1_2375 ec83087_5791_1_2312

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3469 :
    Nat :=
  Nat.add ec83087_5791_1_2391 ec83087_5791_1_2263

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3470 :
    Nat :=
  ec83087_5791_1_2608 ec83087_5791_1_2087

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3471 :
    Nat :=
  ec83087_5791_1_2621 ec83087_5791_1_2087

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3472 :
    Nat :=
  Nat.add ec83087_5791_1_2418 ec83087_5791_1_2285

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3473 :
    Nat :=
  ec83087_5791_1_2570 ec83087_5791_1_2107

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3474 :
    Nat :=
  ec83087_5791_1_2571 ec83087_5791_1_2164

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3475 :
    Nat :=
  ec83087_5791_1_2568 ec83087_5791_1_2164

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3476 :
    Nat :=
  ec83087_5791_1_26 ec83087_5791_1_3452

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3477 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 98085409592356419987663645644696289603194880) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 98085409592356419987663645644696289603194880) ec83087_5791_1_418) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 98085409592356419987663645644696289603194880) ec83087_5791_1_418 (ec83087_5791_1_1379 p) (ec83087_5791_1_3004 p m ν ℓ)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3478 :
    Nat :=
  ec83087_5791_1_30 ec83087_5791_1_3445

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3479 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 98085409592356419987663645644701443563950080) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 98085409592356419987663645644701443563950080) ec83087_5791_1_323) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 98085409592356419987663645644701443563950080) ec83087_5791_1_323 (ec83087_5791_1_1379 p) (ec83087_5791_1_3002 p m ν ℓ)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3480 :
    Nat :=
  ec83087_5791_1_26 ec83087_5791_1_3453

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3481 :
    Nat :=
  ec83087_5791_1_15 ec83087_5791_1_3448

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3482 :
    Nat :=
  ec83087_5791_1_2568 ec83087_5791_1_2194

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3483 :
    Nat :=
  ec83087_5791_1_2571 ec83087_5791_1_2194

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3484 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 155768910509734579711761634688803011821588) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 155768910509734579711761634688803011821588) ec83087_5791_1_179) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 155768910509734579711761634688803011821588) ec83087_5791_1_179 (ec83087_5791_1_2145 p m ν ℓ) (ec83087_5791_1_2463 p m ν ℓ)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3485 :
    Nat :=
  Nat.add ec83087_5791_1_2268 ec83087_5791_1_2444

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3486 :
    Nat :=
  Nat.add ec83087_5791_1_2584 ec83087_5791_1_2138

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3487 :
    Nat :=
  ec83087_5791_1_2621 ec83087_5791_1_2119

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3488 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 155768910509734579711761634688923270905876) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 155768910509734579711761634688923270905876) ec83087_5791_1_162) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 155768910509734579711761634688923270905876) ec83087_5791_1_162 (ec83087_5791_1_2145 p m ν ℓ) (ec83087_5791_1_2445 p m ν ℓ)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3489 :
    Nat :=
  Nat.add ec83087_5791_1_2411 ec83087_5791_1_2321

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3490 :
    Nat :=
  ec83087_5791_1_2570 ec83087_5791_1_2217

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3491 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7839465020631392678532541054980) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7839465020631392678532541054980) ec83087_5791_1_230) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7839465020631392678532541054980) ec83087_5791_1_230 (ec83087_5791_1_2145 p m ν ℓ) (ec83087_5791_1_2471 p m ν ℓ)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3492 :
    Nat :=
  Nat.add ec83087_5791_1_2306 ec83087_5791_1_2423

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3493 :
    Nat :=
  ec83087_5791_1_2608 ec83087_5791_1_2119

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3494 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 31357860082525570714130163433476) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 31357860082525570714130163433476) ec83087_5791_1_184) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 31357860082525570714130163433476) ec83087_5791_1_184 (ec83087_5791_1_2145 p m ν ℓ) (ec83087_5791_1_2476 p m ν ℓ)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3496 :
    Nat :=
  ec83087_5791_1_2569 ec83087_5791_1_2217

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3497 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 811748818943999)) ec83087_5791_1_3472

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3498 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6338253001141147008514342539257448800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6338253001141147008514342539257448800) ec83087_5791_1_615) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6338253001141147008514342539257448800) ec83087_5791_1_615 (ec83087_5791_1_1417 p) (ec83087_5791_1_2991 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3499 :
    Nat :=
  ec83087_5791_1_48 ec83087_5791_1_3469

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3500 :
    Nat :=
  ec83087_5791_1_68 ec83087_5791_1_3465

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3501 :
    Nat :=
  ec83087_5791_1_51 ec83087_5791_1_3466

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3502 :
    Nat :=
  ec83087_5791_1_65 ec83087_5791_1_3468

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3503 :
    Nat :=
  ec83087_5791_1_2608 ec83087_5791_1_2205

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3504 :
    Nat :=
  ec83087_5791_1_2571 ec83087_5791_1_2241

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3505 :
    Nat :=
  ec83087_5791_1_2569 ec83087_5791_1_2229

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3506 :
    Nat :=
  Nat.add ec83087_5791_1_2447 ec83087_5791_1_2297

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3507 :
    Nat :=
  Nat.add ec83087_5791_1_2474 ec83087_5791_1_2326

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3508 :
    Nat :=
  ec83087_5791_1_2570 ec83087_5791_1_2229

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3509 :
    Nat :=
  ec83087_5791_1_2621 ec83087_5791_1_2205

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3510 :
    Nat :=
  Nat.add ec83087_5791_1_2061 ec83087_5791_1_2711

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3511 :
    Nat :=
  Nat.add ec83087_5791_1_2461 ec83087_5791_1_2299

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3512 :
    Nat :=
  ec83087_5791_1_2568 ec83087_5791_1_2241

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3513 :
    Nat :=
  ec83087_5791_1_10 ec83087_5791_1_3492

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3514 :
    Nat :=
  ec83087_5791_1_10 ec83087_5791_1_3489

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3515 :
    Nat :=
  ec83087_5791_1_48 ec83087_5791_1_3485

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3516 :
    Nat :=
  ec83087_5791_1_69 ec83087_5791_1_3486

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3517 :
    Nat :=
  ec83087_5791_1_2569 ec83087_5791_1_2262

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3518 :
    Nat :=
  Nat.add ec83087_5791_1_2353 ec83087_5791_1_2440

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3519 :
    Nat :=
  Nat.add ec83087_5791_1_2307 ec83087_5791_1_2498

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3520 :
    Nat :=
  Nat.add ec83087_5791_1_2317 ec83087_5791_1_2523

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3521 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2180688621548613905737599514169592395304960) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2180688621548613905737599514169592395304960) ec83087_5791_1_930) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2180688621548613905737599514169592395304960) ec83087_5791_1_930 (ec83087_5791_1_363 p) (ec83087_5791_1_3256 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3522 :
    Nat :=
  Nat.add ec83087_5791_1_2323 ec83087_5791_1_2507

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3523 :
    Nat :=
  ec83087_5791_1_2621 ec83087_5791_1_2231

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3524 :
    Nat :=
  Nat.add ec83087_5791_1_2659 ec83087_5791_1_2199

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3525 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 23768448754279301208141808232672993280) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23768448754279301208141808232672993280) ec83087_5791_1_905) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 23768448754279301208141808232672993280) ec83087_5791_1_905 (ec83087_5791_1_363 p) (ec83087_5791_1_3242 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3526 :
    Nat :=
  ec83087_5791_1_2571 ec83087_5791_1_2265

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3527 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4753689895926958609367725668041490472) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4753689895926958609367725668041490472) ec83087_5791_1_191) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4753689895926958609367725668041490472) ec83087_5791_1_191 (ec83087_5791_1_2184 p m ν ℓ) (ec83087_5791_1_2516 p m ν ℓ)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3528 :
    Nat :=
  ec83087_5791_1_2568 ec83087_5791_1_2265

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3529 :
    Nat :=
  ec83087_5791_1_2570 ec83087_5791_1_2262

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3530 :
    Nat :=
  Nat.add ec83087_5791_1_2664 ec83087_5791_1_2201

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3531 :
    Nat :=
  ec83087_5791_1_2608 ec83087_5791_1_2231

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3532 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4753689895926958609367725668037820456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4753689895926958609367725668037820456) ec83087_5791_1_167) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4753689895926958609367725668037820456) ec83087_5791_1_167 (ec83087_5791_1_2184 p m ν ℓ) (ec83087_5791_1_2513 p m ν ℓ)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3533 :
    Nat :=
  Nat.add ec83087_5791_1_2635 ec83087_5791_1_2215

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3534 :
    Nat :=
  ec83087_5791_1_106 ec83087_5791_1_3511

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3535 :
    Nat :=
  ec83087_5791_1_82 ec83087_5791_1_3506

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3536 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 7)) ec83087_5791_1_3510

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3537 :
    Nat :=
  ec83087_5791_1_7 ec83087_5791_1_3507

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3538 :
    Nat :=
  ec83087_5791_1_2568 ec83087_5791_1_2325

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3539 :
    Nat :=
  Nat.add ec83087_5791_1_2069 ec83087_5791_1_2773

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3540 :
    Nat :=
  Nat.add ec83087_5791_1_2077 ec83087_5791_1_2760

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3541 :
    Nat :=
  ec83087_5791_1_2621 ec83087_5791_1_2278

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3542 :
    Nat :=
  ec83087_5791_1_2569 ec83087_5791_1_2333

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3543 :
    Nat :=
  ec83087_5791_1_2570 ec83087_5791_1_2333

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3544 :
    Nat :=
  Nat.add ec83087_5791_1_2076 ec83087_5791_1_2755

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3545 :
    Nat :=
  ec83087_5791_1_2571 ec83087_5791_1_2325

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3546 :
    Nat :=
  Nat.add ec83087_5791_1_2335 ec83087_5791_1_2536

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3547 :
    Nat :=
  Nat.add ec83087_5791_1_2766 ec83087_5791_1_2074

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3548 :
    Nat :=
  Nat.add ec83087_5791_1_2465 ec83087_5791_1_2410

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3549 :
    Nat :=
  Nat.add ec83087_5791_1_2277 ec83087_5791_1_2579

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3550 :
    Nat :=
  ec83087_5791_1_2608 ec83087_5791_1_2278

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3551 :
    Nat :=
  ec83087_5791_1_7 ec83087_5791_1_3520

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3552 :
    Nat :=
  ec83087_5791_1_82 ec83087_5791_1_3522

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3553 :
    Nat :=
  ec83087_5791_1_106 ec83087_5791_1_3519

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3554 :
    OAI.NumberTheory.ABC.Effective.Params → Nat → Nat → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 99827484767973065384100894992936468524) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 99827484767973065384100894992936468524) ec83087_5791_1_216) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 99827484767973065384100894992936468524) ec83087_5791_1_216 (ec83087_5791_1_1418 p) (ec83087_5791_1_3142 m ν t)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3555 :
    Nat :=
  ec83087_5791_1_2568 ec83087_5791_1_2372

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3556 :
    Nat :=
  Nat.add ec83087_5791_1_2510 ec83087_5791_1_2385

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3557 :
    Nat :=
  Nat.add ec83087_5791_1_2502 ec83087_5791_1_2402

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3558 :
    Nat :=
  Nat.add ec83087_5791_1_1998 ec83087_5791_1_2845

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3559 :
    Nat :=
  Nat.add ec83087_5791_1_2080 ec83087_5791_1_2805

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3560 :
    Nat :=
  ec83087_5791_1_2570 ec83087_5791_1_2358

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3561 :
    Nat :=
  ec83087_5791_1_2571 ec83087_5791_1_2372

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3562 :
    Nat :=
  ec83087_5791_1_2569 ec83087_5791_1_2358

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3563 :
    Nat :=
  ec83087_5791_1_2608 ec83087_5791_1_2303

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3564 :
    Nat :=
  ec83087_5791_1_2621 ec83087_5791_1_2303

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3565 :
    Nat :=
  Nat.add ec83087_5791_1_2422 ec83087_5791_1_2499

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3567 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 155768910509734579711761634688803011821588) ec83087_5791_1_361 (ec83087_5791_1_3484 p m ν ℓ)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3574 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 155768910509734579711761634688923270905876) ec83087_5791_1_421 (ec83087_5791_1_3488 p m ν ℓ)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3575 :
    Nat :=
  ec83087_5791_1_10 ec83087_5791_1_3549

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3576 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7839465020631392678532541054980) ec83087_5791_1_350 (ec83087_5791_1_3491 p m ν ℓ)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3577 :
    Nat :=
  ec83087_5791_1_55 ec83087_5791_1_3540

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3578 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 803327)) ec83087_5791_1_3548

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3583 :
    Nat :=
  ec83087_5791_1_65 ec83087_5791_1_3546

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3585 :
    Nat :=
  ec83087_5791_1_15 ec83087_5791_1_3544

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3587 :
    Nat :=
  ec83087_5791_1_55 ec83087_5791_1_3539

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3591 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 31357860082525570714130163433476) ec83087_5791_1_322 (ec83087_5791_1_3494 p m ν ℓ)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3594 :
    Nat :=
  Nat.mul (nat_lit 2) ec83087_5791_1_3555

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3595 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 72535551390487039327510462464120) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 72535551390487039327510462464120) ec83087_5791_1_376) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 72535551390487039327510462464120) ec83087_5791_1_376 (ec83087_5791_1_1601 p) (ec83087_5791_1_3032 p m ν ℓ)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3597 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 72535551390487039327510462464200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 72535551390487039327510462464200) ec83087_5791_1_385) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 72535551390487039327510462464200) ec83087_5791_1_385 (ec83087_5791_1_1601 p) (ec83087_5791_1_3034 p m ν ℓ)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3598 :
    Nat :=
  ec83087_5791_1_2568 ec83087_5791_1_2394

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3599 :
    Nat :=
  ec83087_5791_1_2570 ec83087_5791_1_2387

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3600 :
    Nat :=
  Nat.add ec83087_5791_1_2537 ec83087_5791_1_2395

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3604 :
    Nat :=
  Nat.add ec83087_5791_1_1984 ec83087_5791_1_2859

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3605 :
    Nat :=
  ec83087_5791_1_2571 ec83087_5791_1_2394

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3607 :
    Nat :=
  ec83087_5791_1_2621 ec83087_5791_1_2369

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3611 :
    Nat :=
  Nat.add ec83087_5791_1_2547 ec83087_5791_1_2399

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3612 :
    Nat :=
  ec83087_5791_1_2569 ec83087_5791_1_2387

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3615 :
    Nat :=
  Nat.mul (nat_lit 2) ec83087_5791_1_3562

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3617 :
    Nat :=
  ec83087_5791_1_2608 ec83087_5791_1_2369

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3618 :
    Nat :=
  Nat.add ec83087_5791_1_1817 ec83087_5791_1_2998

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3619 :
    Nat :=
  ec83087_5791_1_69 ec83087_5791_1_3556

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3620 :
    Nat :=
  ec83087_5791_1_26 ec83087_5791_1_3559

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3621 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 46205001983)) ec83087_5791_1_3557

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3622 :
    Nat :=
  ec83087_5791_1_4 ec83087_5791_1_3558

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3623 :
    Nat :=
  ec83087_5791_1_69 ec83087_5791_1_3565

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3624 :
    Nat :=
  ec83087_5791_1_2608 ec83087_5791_1_2409

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3625 :
    Nat :=
  ec83087_5791_1_2621 ec83087_5791_1_2409

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3626 :
    Nat :=
  Nat.add ec83087_5791_1_2549 ec83087_5791_1_2427

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3627 :
    Nat :=
  ec83087_5791_1_2571 ec83087_5791_1_2450

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3628 :
    Nat :=
  ec83087_5791_1_2569 ec83087_5791_1_2451

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3629 :
    Nat :=
  Nat.add ec83087_5791_1_2544 ec83087_5791_1_2472

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3630 :
    Nat :=
  Nat.add ec83087_5791_1_2456 ec83087_5791_1_2551

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3631 :
    Nat :=
  ec83087_5791_1_2570 ec83087_5791_1_2451

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3632 :
    Nat :=
  Nat.add ec83087_5791_1_2449 ec83087_5791_1_2541

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3633 :
    Nat :=
  Nat.add ec83087_5791_1_2560 ec83087_5791_1_2442

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3634 :
    Nat :=
  Nat.add ec83087_5791_1_2533 ec83087_5791_1_2437

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3635 :
    Nat :=
  Nat.add ec83087_5791_1_2405 ec83087_5791_1_2590

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3636 :
    Nat :=
  Nat.add ec83087_5791_1_2477 ec83087_5791_1_2542

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3637 :
    Nat :=
  ec83087_5791_1_2568 ec83087_5791_1_2450

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3638 :
    Nat :=
  Nat.add ec83087_5791_1_2539 ec83087_5791_1_2434

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3641 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4753689895926958609367725668037820456) ec83087_5791_1_351 (ec83087_5791_1_3532 p m ν ℓ)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3644 :
    Nat :=
  ec83087_5791_1_4 ec83087_5791_1_3604

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3645 :
    Nat :=
  ec83087_5791_1_91 ec83087_5791_1_3618

end

end OAI.NumberTheory.ABC.Effective.Fold
end
end


