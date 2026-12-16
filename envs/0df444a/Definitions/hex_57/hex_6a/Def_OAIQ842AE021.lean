-- Prove2me | Definitions.hex_57.hex_6a.Def_OAIQ842AE021
-- name    : OAIQ842AE021
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T01:31:23.836663+00:00
-- url     : https://prove2.me/theorems/576afc85-95c8-5109-a720-813f35a72b58
-- title:
--   Definitions bundle OAIQ842AE021 of the split of OpenAI, The abc conjecture
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.ABC.Effective.log_radical_bound`, `OAI.NumberTheory.ABC.Effective.explicit_abc_bound`, `OAI.NumberTheory.ABC.Effective.strict_cutoff`, `OAI.NumberTheory.ABC.Effective.optimal_multiplier`, `OAI.NumberTheory.ABC.Effective.primrec_maximizers` and `OAI.NumberTheory.ABC.Effective.primrec_optimum`, carved from OpenAI's openai/math development (OpenAI, *The abc conjecture*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 734 declarations of OpenAI's Lean: 734 definitions. The definitions and types are `OAI.NumberTheory.ABC.Effective.Fold.ec83087_5791_1_1587`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_5791_1_1588`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_5791_1_1589`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_5791_1_1590`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_5791_1_1591`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_5791_1_1592`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_5791_1_1593`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_5791_1_1594`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_5791_1_1595`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_5791_1_1596`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_5791_1_1597`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_5791_1_1598`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_5791_1_1599`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_5791_1_1600`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_5791_1_1601`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_5791_1_1602`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_5791_1_1603`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_5791_1_1604`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_5791_1_1605`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_5791_1_1607`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_5791_1_1608`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_5791_1_1609`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_5791_1_1610`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_5791_1_1611`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_5791_1_1612`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_5791_1_1613`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_5791_1_1614`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_5791_1_1615`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_5791_1_1616`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_5791_1_1617`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_5791_1_1618`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_5791_1_1619`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_5791_1_1620`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_5791_1_1621`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_5791_1_1622`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_5791_1_1623`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_5791_1_1624`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_5791_1_1625`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_5791_1_1626`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_5791_1_1627` and 694 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`ABC_Effective_Fold_CongruenceBridge`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ABC/Effective/Fold/CongruenceBridge.lean).
--
--   **Imports.** It imports the bundle `OAIQ842AE020` of this split.
--
--   **Imported by** (directly, in this split): the bundle `OAIQ842AE022`.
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
import Definitions.hex_a5.hex_d3.Def_OAIQ842AE020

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
@[reducible] noncomputable def ec83087_5791_1_60 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) (nat_lit 1)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_249 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) ec83087_5791_1_60

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_603 :
    Nat :=
  ec83087_5791_1_488 (nat_lit 1)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_639 :
    Nat :=
  ec83087_5791_1_466 (nat_lit 1)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_754 :
    Nat :=
  ec83087_5791_1_515 ec83087_5791_1_103

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_777 :
    Nat :=
  ec83087_5791_1_536 ec83087_5791_1_3

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_781 :
    Nat :=
  Nat.add (nat_lit 0) ec83087_5791_1_603

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_863 :
    Nat :=
  ec83087_5791_1_500 ec83087_5791_1_107

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_889 :
    Nat :=
  ec83087_5791_1_526 ec83087_5791_1_37

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_922 :
    Nat :=
  ec83087_5791_1_509 ec83087_5791_1_88

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_958 :
    Nat → Nat :=
  Nat.add ec83087_5791_1_781

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_991 :
    Nat :=
  Nat.mul (nat_lit 7) ec83087_5791_1_780

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_992 :
    Nat :=
  Nat.mul (nat_lit 20493) ec83087_5791_1_795

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_998 :
    Nat :=
  ec83087_5791_1_723 ec83087_5791_1_81

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1587 :
    Nat :=
  Nat.mul (nat_lit 70) ec83087_5791_1_1540

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1588 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23768448754279301208141808232672993280) ec83087_5791_1_1558

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1589 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec83087_5791_1_1540

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1590 :
    Nat :=
  ec83087_5791_1_1529 ec83087_5791_1_25

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1591 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_5791_1_1539 p m ℓ)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1592 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 99827484767973065384100894992936468524) ec83087_5791_1_1571

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1593 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7986198781437845230728071599434498062400) ec83087_5791_1_1552

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1594 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 98085409592356419987663645644696289603194880) ec83087_5791_1_1547

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1595 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 998274847679730653841008949929312267600) ec83087_5791_1_1570

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1596 :
    Nat :=
  Nat.mul (nat_lit 18446744073709551616) ec83087_5791_1_1557

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1597 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 998274847679730653841008949929406270800) ec83087_5791_1_1565

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1598 :
    Nat :=
  Nat.add ec83087_5791_1_992 ec83087_5791_1_1247

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1599 :
    Nat :=
  Nat.add ec83087_5791_1_1245 ec83087_5791_1_991

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1600 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 98085409592356419987663645644701443563950080) ec83087_5791_1_1566

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1601 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_5791_1_1534 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1602 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2180688621548613905737599514169592395304960) ec83087_5791_1_1562

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1603 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) (ec83087_5791_1_1534 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1604 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 598964908607838392304605369957603083020) ec83087_5791_1_1543

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1605 :
    Nat :=
  ec83087_5791_1_1528 ec83087_5791_1_25

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1607 :
    Nat :=
  ec83087_5791_1_127 ec83087_5791_1_1541

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1608 :
    Nat :=
  ec83087_5791_1_102 ec83087_5791_1_1553

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1609 :
    Nat :=
  ec83087_5791_1_102 ec83087_5791_1_1542

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1610 :
    Nat :=
  ec83087_5791_1_102 ec83087_5791_1_1564

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1611 :
    Nat :=
  ec83087_5791_1_102 ec83087_5791_1_1554

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1612 :
    Nat :=
  ec83087_5791_1_58 ec83087_5791_1_1556

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1613 :
    Nat :=
  ec83087_5791_1_102 ec83087_5791_1_1568

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1614 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) ec83087_5791_1_280 (ec83087_5791_1_1255 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1615 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  fun (m : Nat) ↦ ec83087_5791_1_86 (ec83087_5791_1_1526 m) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1616 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404) ec83087_5791_1_66) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404) ec83087_5791_1_66 (ec83087_5791_1_1310 p) (ec83087_5791_1_707 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1617 :
    Nat :=
  ec83087_5791_1_1529 ec83087_5791_1_253

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1618 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 998274847679730653841008949929312267600) ec83087_5791_1_1595

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1619 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 98085409592356419987663645644696289603194880) ec83087_5791_1_1594

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1620 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29948245430391919615230268497876222836) ec83087_5791_1_1585

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1621 :
    Nat :=
  Nat.add ec83087_5791_1_1205 ec83087_5791_1_1206

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1622 :
    Nat :=
  Nat.add ec83087_5791_1_763 ec83087_5791_1_1328

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1623 :
    Nat :=
  Nat.add ec83087_5791_1_889 ec83087_5791_1_1326

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1624 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 98085409592356419987663645644701443563950080) ec83087_5791_1_1600

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1625 :
    Nat :=
  Nat.add ec83087_5791_1_1391 ec83087_5791_1_603

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1626 :
    Nat :=
  Nat.add ec83087_5791_1_754 ec83087_5791_1_1372

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1627 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5791_1_393 ec83087_5791_1_280 (ec83087_5791_1_1318 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1628 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 598964908607838392304605369957603083020) ec83087_5791_1_1604

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1629 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7986198781437845230728071599434498062400) ec83087_5791_1_1593

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1630 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4004) ec83087_5791_1_137) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4004) ec83087_5791_1_137 (ec83087_5791_1_157 p) (ec83087_5791_1_1436 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1631 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3400) ec83087_5791_1_99) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3400) ec83087_5791_1_99 ec83087_5791_1_153 ec83087_5791_1_1431

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1632 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) (nat_lit 1)) :=
  fun (m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24) (nat_lit 1) (ec83087_5791_1_1526 m) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 24))

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1633 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) ec83087_5791_1_85) :=
  ec83087_5791_1_159 ec83087_5791_1_1270 ec83087_5791_1_897

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1634 :
    Nat :=
  ec83087_5791_1_1528 ec83087_5791_1_253

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1635 :
    Nat :=
  Nat.add ec83087_5791_1_863 ec83087_5791_1_1346

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1636 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23768448754279301208141808232672993280) ec83087_5791_1_1588

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1637 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 998274847679730653841008949929406270800) ec83087_5791_1_1597

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1638 :
    Nat :=
  Nat.add ec83087_5791_1_1226 ec83087_5791_1_1227

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1639 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2180688621548613905737599514169592395304960) ec83087_5791_1_1602

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1640 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2644) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2644) ec83087_5791_1_53) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2644) ec83087_5791_1_53 ec83087_5791_1_142 ec83087_5791_1_1437

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1641 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2180764680584627599501775473256350867788480) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2180764680584627599501775473256350867788480) ec83087_5791_1_112) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2180764680584627599501775473256350867788480) ec83087_5791_1_112 ec83087_5791_1_1270 ec83087_5791_1_807

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1642 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2180764680584627599501775473256350867788480) ec83087_5791_1_1584

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1643 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 99827484767973065384100894992936468524) ec83087_5791_1_1592

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1644 :
    Nat :=
  Nat.add ec83087_5791_1_922 ec83087_5791_1_1370

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1645 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 324) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 324) ec83087_5791_1_138) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 324) ec83087_5791_1_138 (ec83087_5791_1_1301 p) (ec83087_5791_1_625 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1646 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) (nat_lit 1)) :=
  fun (m : Nat) ↦ ec83087_5791_1_93 (ec83087_5791_1_1525 m) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 44))

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1647 :
    Nat :=
  Nat.add ec83087_5791_1_777 ec83087_5791_1_1357

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1648 :
    Nat :=
  Nat.add ec83087_5791_1_1361 ec83087_5791_1_797

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1649 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7986198781437845230728071599436872923200) ec83087_5791_1_1586

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1650 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec83087_5791_1_72) :=
  ec83087_5791_1_246 ec83087_5791_1_1270 ec83087_5791_1_786

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1651 :
    Nat :=
  ec83087_5791_1_4 ec83087_5791_1_1598

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1652 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 1584563250285286751870741567661670329)) ec83087_5791_1_1583

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1653 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 4095)) ec83087_5791_1_1599

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1655 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 598964908607838392304605369957603083020) ec83087_5791_1_1628

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1656 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 72535551390487039327510462464200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 72535551390487039327510462464200) ec83087_5791_1_77) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 72535551390487039327510462464200) ec83087_5791_1_77 ec83087_5791_1_1289 ec83087_5791_1_809

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1657 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 98085409592356419987663645644701443563950080) ec83087_5791_1_1624

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1658 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 73786976294838206468004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 73786976294838206468004) ec83087_5791_1_132) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 73786976294838206468004) ec83087_5791_1_132 (ec83087_5791_1_1304 p) ec83087_5791_1_900

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1659 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2180688621548613905737599514169592395304960) ec83087_5791_1_1639

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1660 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) ec83087_5791_1_80) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) ec83087_5791_1_80 ec83087_5791_1_1289 ec83087_5791_1_862

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1661 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 221360928884514619392016) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 221360928884514619392016) ec83087_5791_1_78) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 221360928884514619392016) ec83087_5791_1_78 (ec83087_5791_1_1299 p) ec83087_5791_1_772

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1662 :
    Nat :=
  Nat.add ec83087_5791_1_1337 ec83087_5791_1_1000

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1663 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 998274847679730653841008949929312267600) ec83087_5791_1_1618

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1664 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2180764680584627599501775473256350867788480) ec83087_5791_1_1642

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1665 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7986198781437845230728071599434498062400) ec83087_5791_1_1629

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1666 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1178031683006365700004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1178031683006365700004) ec83087_5791_1_34) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1178031683006365700004) ec83087_5791_1_34 (ec83087_5791_1_1304 p) ec83087_5791_1_738

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1667 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 72535551390487039327510462464120) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 72535551390487039327510462464120) ec83087_5791_1_61) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 72535551390487039327510462464120) ec83087_5791_1_61 ec83087_5791_1_1289 ec83087_5791_1_815

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1668 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3534095049019097088016) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3534095049019097088016) ec83087_5791_1_27) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3534095049019097088016) ec83087_5791_1_27 (ec83087_5791_1_1299 p) ec83087_5791_1_800

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1669 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29948245430391919615230268497876222836) ec83087_5791_1_1620

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1670 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7986198781437845230728071599436872923200) ec83087_5791_1_1649

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1671 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 72535551390487039327510462464280) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 72535551390487039327510462464280) ec83087_5791_1_109) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 72535551390487039327510462464280) ec83087_5791_1_109 ec83087_5791_1_1289 ec83087_5791_1_853

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1672 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_5791_1_1627 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1673 :
    Nat :=
  Nat.add ec83087_5791_1_1462 ec83087_5791_1_639

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1674 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 23768448754279301208141808232672993280) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23768448754279301208141808232672993280) ec83087_5791_1_97) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 23768448754279301208141808232672993280) ec83087_5791_1_97 ec83087_5791_1_1289 ec83087_5791_1_748

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1675 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) ec83087_5791_1_111) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) ec83087_5791_1_111 ec83087_5791_1_1289 ec83087_5791_1_744

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1676 :
    Nat :=
  Nat.add ec83087_5791_1_1352 ec83087_5791_1_982

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1677 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) ec83087_5791_1_60) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) ec83087_5791_1_60 ec83087_5791_1_1289 ec83087_5791_1_766

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1678 :
    Nat :=
  ec83087_5791_1_1528 ec83087_5791_1_399

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1679 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 99827484767973065384100894992936468524) ec83087_5791_1_1643

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1680 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 98085409592356419987663645644696289603194880) ec83087_5791_1_1619

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1681 :
    Nat :=
  ec83087_5791_1_1529 ec83087_5791_1_399

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1682 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23768448754279301208141808232672993280) ec83087_5791_1_1636

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1683 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 998274847679730653841008949929406270800) ec83087_5791_1_1637

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1685 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 676) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 676) ec83087_5791_1_122) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 676) ec83087_5791_1_122 ec83087_5791_1_1289 ec83087_5791_1_762

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1686 :
    Nat :=
  ec83087_5791_1_15 ec83087_5791_1_1647

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1688 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  ec83087_5791_1_581 ec83087_5791_1_1504

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1689 :
    Nat :=
  ec83087_5791_1_129 ec83087_5791_1_1626

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1695 :
    Nat :=
  ec83087_5791_1_15 ec83087_5791_1_1635

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1696 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 115327369472) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 115327369472) ec83087_5791_1_115) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 115327369472) ec83087_5791_1_115 (ec83087_5791_1_1316 p) ec83087_5791_1_872

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1698 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48) ec83087_5791_1_429 ec83087_5791_1_1519

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1701 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1178031683010822148) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1178031683010822148) ec83087_5791_1_116) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1178031683010822148) ec83087_5791_1_116 (ec83087_5791_1_1315 p) ec83087_5791_1_828

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1702 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48357032784585166988247302148) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48357032784585166988247302148) ec83087_5791_1_94) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 48357032784585166988247302148) ec83087_5791_1_94 (ec83087_5791_1_1315 p) ec83087_5791_1_914

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1706 :
    Nat :=
  Nat.add ec83087_5791_1_1012 ec83087_5791_1_1394

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1708 :
    Nat :=
  Nat.add ec83087_5791_1_1163 ec83087_5791_1_1325

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1710 :
    Nat :=
  ec83087_5791_1_1528 ec83087_5791_1_615

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1711 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7986198781437845230728071599434498062400) ec83087_5791_1_1665

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1712 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2180688621548613905737599514169592395304960) ec83087_5791_1_1659

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1714 :
    Nat :=
  ec83087_5791_1_1529 ec83087_5791_1_615

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1715 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_5791_1_1601 p) ec83087_5791_1_221

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1716 :
    Nat :=
  Nat.add ec83087_5791_1_1179 ec83087_5791_1_1344

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1717 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 98085409592356419987663645644696289603194880) ec83087_5791_1_1680

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1718 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 998274847679730653841008949929406270800) ec83087_5791_1_1683

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1720 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 998274847679730653841008949929312267600) ec83087_5791_1_1663

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1721 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec83087_5791_1_1672 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1722 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2180764680584627599501775473256350867788480) ec83087_5791_1_1664

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1723 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 98085409592356419987663645644701443563950080) ec83087_5791_1_1657

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1724 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7986198781437845230728071599436872923200) ec83087_5791_1_1670

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1725 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 598964908607838392304605369957603083020) ec83087_5791_1_1655

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1726 :
    Nat :=
  Nat.add ec83087_5791_1_1165 ec83087_5791_1_1362

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1728 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec83087_5791_1_72) :=
  ec83087_5791_1_246 ec83087_5791_1_1289 ec83087_5791_1_1016

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1729 :
    Nat :=
  Nat.add ec83087_5791_1_1125 ec83087_5791_1_1363

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1730 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23768448754279301208141808232672993280) ec83087_5791_1_1682

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1732 :
    Nat :=
  Nat.mul (nat_lit 100) ec83087_5791_1_1681

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1733 :
    Nat :=
  Nat.add ec83087_5791_1_1164 ec83087_5791_1_1349

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1734 :
    Nat :=
  Nat.add ec83087_5791_1_1142 ec83087_5791_1_1366

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1736 :
    Nat :=
  Nat.add ec83087_5791_1_1126 ec83087_5791_1_1336

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1737 :
    Nat :=
  Nat.mul (nat_lit 1) ec83087_5791_1_1678

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1738 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 99827484767973065384100894992936468524) ec83087_5791_1_1679

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1739 :
    Nat :=
  Nat.add ec83087_5791_1_1175 ec83087_5791_1_1332

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1740 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29948245430391919615230268497876222836) ec83087_5791_1_1669

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1741 :
    Nat :=
  Nat.add ec83087_5791_1_1138 ec83087_5791_1_1329

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1743 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17975337000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17975337000004) ec83087_5791_1_38) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17975337000004) ec83087_5791_1_38 (ec83087_5791_1_1381 p) ec83087_5791_1_845

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1744 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1382920) ec83087_5791_1_335 ec83087_5791_1_1561

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1745 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2180688621548613905737599514169592395304960) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2180688621548613905737599514169592395304960) ec83087_5791_1_121) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2180688621548613905737599514169592395304960) ec83087_5791_1_121 (ec83087_5791_1_1379 p) ec83087_5791_1_749

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1750 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7346224) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7346224) ec83087_5791_1_17) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7346224) ec83087_5791_1_17 (ec83087_5791_1_1379 p) ec83087_5791_1_774

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1751 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5791_1_1738

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1753 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_5791_1_1591 p m ℓ) (ec83087_5791_1_289 ν)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1754 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5791_1_1738

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1755 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 737869762948382064680004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 737869762948382064680004) ec83087_5791_1_71) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 737869762948382064680004) ec83087_5791_1_71 (ec83087_5791_1_1381 p) ec83087_5791_1_855

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1757 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 998274847679730653841008949929406270800) ec83087_5791_1_1718

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1759 :
    Nat :=
  ec83087_5791_1_1754 (nat_lit 1)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1761 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7986198781437845230728071599434498062400) ec83087_5791_1_1711

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1762 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29948245430391919615230268497876222836) ec83087_5791_1_1740

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1763 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 598964908607838392304605369957603083020) ec83087_5791_1_1725

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1764 :
    Nat :=
  ec83087_5791_1_1529 ec83087_5791_1_827

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1765 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2180688621548613905737599514169592395304960) ec83087_5791_1_1712

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1766 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec83087_5791_1_72) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5791_1_1502 p (ec83087_5791_1_950 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1767 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 998274847679730653841008949929312267600) ec83087_5791_1_1720

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1768 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6338253001141147008514342539257448800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6338253001141147008514342539257448800) ec83087_5791_1_25) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6338253001141147008514342539257448800) ec83087_5791_1_25 (ec83087_5791_1_1418 p) ec83087_5791_1_895

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1770 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23768448754279301208141808232672993280) ec83087_5791_1_1730

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1771 :
    Nat :=
  ec83087_5791_1_1528 ec83087_5791_1_827

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1773 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7986198781437845230728071599436872923200) ec83087_5791_1_1724

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1774 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 98085409592356419987663645644701443563950080) ec83087_5791_1_1723

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1776 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 98085409592356419987663645644696289603194880) ec83087_5791_1_1717

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1777 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2180764680584627599501775473256350867788480) ec83087_5791_1_1722

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1778 :
    Nat :=
  Nat.add ec83087_5791_1_998 ec83087_5791_1_1465

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1779 :
    Nat :=
  ec83087_5791_1_102 ec83087_5791_1_1708

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1781 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 324) ec83087_5791_1_225 (ec83087_5791_1_1645 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1783 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 404) ec83087_5791_1_174 (ec83087_5791_1_1616 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1785 :
    Nat :=
  ec83087_5791_1_58 ec83087_5791_1_1736

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1789 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  ec83087_5791_1_420 ec83087_5791_1_1650

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1790 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4004) ec83087_5791_1_196 (ec83087_5791_1_1630 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1791 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2644) ec83087_5791_1_244 ec83087_5791_1_1640

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1798 :
    Nat :=
  ec83087_5791_1_15 ec83087_5791_1_1739

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1800 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3400) ec83087_5791_1_223 ec83087_5791_1_1631

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1801 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5791_1_86 (ec83087_5791_1_1672 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1804 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5791_1_1762

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1805 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5791_1_393 (ec83087_5791_1_1539 p m ℓ) (ec83087_5791_1_154 ν)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1806 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5791_1_1762

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1808 :
    Nat :=
  ec83087_5791_1_102 ec83087_5791_1_1733

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1811 :
    Nat :=
  ec83087_5791_1_15 ec83087_5791_1_1716

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1814 :
    Nat :=
  ec83087_5791_1_1529 ec83087_5791_1_1031

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1815 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 98085409592356419987663645644696289603194880) ec83087_5791_1_1776

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1817 :
    Nat :=
  ec83087_5791_1_1804 (nat_lit 1)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1818 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 998274847679730653841008949929312267600) ec83087_5791_1_1767

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1819 :
    Nat :=
  ec83087_5791_1_1528 ec83087_5791_1_1031

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1820 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2180688621548613905737599514169592395304960) ec83087_5791_1_1765

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1821 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 998274847679730653841008949929406270800) ec83087_5791_1_1757

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1822 :
    Nat :=
  ec83087_5791_1_1751 ec83087_5791_1_42

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1823 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7986198781437845230728071599434498062400) ec83087_5791_1_1761

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1824 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 98085409592356419987663645644701443563950080) ec83087_5791_1_1774

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1825 :
    Nat :=
  ec83087_5791_1_1806 (nat_lit 1)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1827 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23768448754279301208141808232672993280) ec83087_5791_1_1770

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1828 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2180764680584627599501775473256350867788480) ec83087_5791_1_1777

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1829 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7986198781437845230728071599436872923200) ec83087_5791_1_1773

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1830 :
    Nat :=
  ec83087_5791_1_1754 ec83087_5791_1_42

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1831 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 598964908607838392304605369957603083020) ec83087_5791_1_1763

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1833 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) ec83087_5791_1_134) :=
  fun (m : Nat) ↦ ec83087_5791_1_201 (ec83087_5791_1_144 m) (ec83087_5791_1_1646 m)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1835 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5791_1_1831

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1837 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5791_1_1823

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1838 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17874000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) ec83087_5791_1_404) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17874000) ec83087_5791_1_404 ec83087_5791_1_155 ec83087_5791_1_1545

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1839 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5791_1_1823

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1840 :
    Nat :=
  ec83087_5791_1_129 ec83087_5791_1_1778

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1841 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec83087_5791_1_249 ec83087_5791_1_1677

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1843 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5791_1_1831

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1845 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_5791_1_1805 p m ν ℓ)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1846 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 5) (ec83087_5791_1_1805 p m ν ℓ)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1847 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5791_1_1818

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1851 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5791_1_1818

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1852 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 676) ec83087_5791_1_187 ec83087_5791_1_1685

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1854 :
    Nat :=
  Nat.mul (nat_lit 70) ec83087_5791_1_1830

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1855 :
    Nat :=
  ec83087_5791_1_1529 ec83087_5791_1_1171

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1856 :
    Nat :=
  Nat.mul (nat_lit 65536) ec83087_5791_1_1814

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1857 :
    Nat :=
  Nat.add (nat_lit 0) ec83087_5791_1_1830

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1858 :
    Nat :=
  ec83087_5791_1_1843 (nat_lit 1)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1860 :
    Nat :=
  ec83087_5791_1_1804 ec83087_5791_1_123

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1861 :
    Nat :=
  Nat.mul (nat_lit 18446744073709551616) ec83087_5791_1_1822

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1862 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23768448754279301208141808232672993280) ec83087_5791_1_1827

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1863 :
    Nat :=
  ec83087_5791_1_1528 ec83087_5791_1_1171

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1864 :
    Nat :=
  ec83087_5791_1_1851 (nat_lit 1)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1865 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 998274847679730653841008949929406270800) ec83087_5791_1_1821

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1866 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2180764680584627599501775473256350867788480) ec83087_5791_1_1828

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1867 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) ec83087_5791_1_207 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) ec83087_5791_1_207) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) ec83087_5791_1_207 ec83087_5791_1_1693

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1868 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 98085409592356419987663645644701443563950080) ec83087_5791_1_1824

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1869 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 98085409592356419987663645644696289603194880) ec83087_5791_1_1815

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1870 :
    Nat :=
  ec83087_5791_1_1806 ec83087_5791_1_123

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1872 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7986198781437845230728071599436872923200) ec83087_5791_1_1829

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1873 :
    Nat :=
  ec83087_5791_1_1847 (nat_lit 1)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1874 :
    Nat :=
  ec83087_5791_1_1835 (nat_lit 1)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1875 :
    Nat :=
  ec83087_5791_1_1837 (nat_lit 1)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1877 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_5791_1_1672 p) (ec83087_5791_1_362 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1878 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec83087_5791_1_1830

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1879 :
    Nat :=
  ec83087_5791_1_1751 ec83087_5791_1_216

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1880 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2180688621548613905737599514169592395304960) ec83087_5791_1_1820

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1881 :
    Nat :=
  ec83087_5791_1_1754 ec83087_5791_1_216

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1882 :
    Nat :=
  ec83087_5791_1_1839 (nat_lit 1)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1884 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5791_1_393 (ec83087_5791_1_1614 p) (ec83087_5791_1_171 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1885 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) ec83087_5791_1_85) :=
  fun (m : Nat) ↦ ec83087_5791_1_159 (ec83087_5791_1_1526 m) ec83087_5791_1_897

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1887 :
    Nat :=
  ec83087_5791_1_1751 ec83087_5791_1_375

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1888 :
    Nat :=
  ec83087_5791_1_1837 ec83087_5791_1_135

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1890 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 998274847679730653841008949929406270800) ec83087_5791_1_1865

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1891 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2180688621548613905737599514169592395304960) ec83087_5791_1_1880

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1892 :
    Nat :=
  ec83087_5791_1_1529 ec83087_5791_1_1222

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1893 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7986198781437845230728071599436872923200) ec83087_5791_1_1872

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1894 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 98085409592356419987663645644696289603194880) ec83087_5791_1_1869

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1895 :
    Nat :=
  ec83087_5791_1_1843 ec83087_5791_1_63

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1896 :
    Nat :=
  Nat.mul (nat_lit 18446744073709551616) ec83087_5791_1_1860

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1897 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 98085409592356419987663645644701443563950080) ec83087_5791_1_1868

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1898 :
    Nat :=
  ec83087_5791_1_1754 ec83087_5791_1_375

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1899 :
    Nat :=
  ec83087_5791_1_1528 ec83087_5791_1_1222

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1900 :
    Nat :=
  ec83087_5791_1_1851 ec83087_5791_1_35

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1901 :
    Nat :=
  ec83087_5791_1_1804 ec83087_5791_1_236

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1902 :
    Nat :=
  ec83087_5791_1_1839 ec83087_5791_1_135

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1903 :
    Nat :=
  ec83087_5791_1_1847 ec83087_5791_1_35

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1904 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec83087_5791_1_1870

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1905 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23768448754279301208141808232672993280) ec83087_5791_1_1862

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1906 :
    Nat :=
  Nat.add ec83087_5791_1_1548 ec83087_5791_1_1158

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1908 :
    Nat :=
  ec83087_5791_1_1806 ec83087_5791_1_236

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1909 :
    Nat :=
  Nat.add ec83087_5791_1_1538 ec83087_5791_1_1124

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1910 :
    Nat :=
  Nat.mul (nat_lit 10000) ec83087_5791_1_1855

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1911 :
    Nat :=
  ec83087_5791_1_1835 ec83087_5791_1_63

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1912 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2180764680584627599501775473256350867788480) ec83087_5791_1_1866

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1913 :
    Nat :=
  Nat.add ec83087_5791_1_1563 ec83087_5791_1_1167

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1914 :
    Nat :=
  Nat.add (nat_lit 0) ec83087_5791_1_1870

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1915 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) ec83087_5791_1_210) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) ec83087_5791_1_210 ec83087_5791_1_153 ec83087_5791_1_1675

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1916 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 11068046444225730970204) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11068046444225730970204) ec83087_5791_1_242) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 11068046444225730970204) ec83087_5791_1_242 (ec83087_5791_1_1308 p) (ec83087_5791_1_1282 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1917 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5791_1_420 (ec83087_5791_1_1766 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1918 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1178031683006365700004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1178031683006365700004) ec83087_5791_1_237) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1178031683006365700004) ec83087_5791_1_237 (ec83087_5791_1_157 p) (ec83087_5791_1_1666 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1920 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 221360928884514619392016) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 221360928884514619392016) ec83087_5791_1_198) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 221360928884514619392016) ec83087_5791_1_198 (ec83087_5791_1_152 p) (ec83087_5791_1_1661 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1921 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5791_1_393 ec83087_5791_1_1244 (ec83087_5791_1_1314 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1922 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 24956871191993266341964179692310036479)) ec83087_5791_1_1857

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1923 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3534095049019097088016) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3534095049019097088016) ec83087_5791_1_176) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3534095049019097088016) ec83087_5791_1_176 (ec83087_5791_1_152 p) (ec83087_5791_1_1668 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1924 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7253554917687775048236426855004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7253554917687775048236426855004) ec83087_5791_1_213) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7253554917687775048236426855004) ec83087_5791_1_213 (ec83087_5791_1_1308 p) (ec83087_5791_1_1278 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1926 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 73786976294838206468004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 73786976294838206468004) ec83087_5791_1_194) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 73786976294838206468004) ec83087_5791_1_194 (ec83087_5791_1_157 p) (ec83087_5791_1_1658 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1927 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) ec83087_5791_1_188) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) ec83087_5791_1_188 ec83087_5791_1_146 ec83087_5791_1_1660

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1928 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_5791_1_1884 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1931 :
    Nat :=
  Nat.mul (nat_lit 70) ec83087_5791_1_1903

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1932 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23768448754279301208141808232672993280) ec83087_5791_1_1905

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1933 :
    Nat :=
  Nat.mul (nat_lit 18446744073709551616) ec83087_5791_1_1895

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1934 :
    Nat :=
  Nat.add ec83087_5791_1_1621 ec83087_5791_1_1008

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1935 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec83087_5791_1_1911

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1936 :
    Nat :=
  ec83087_5791_1_1806 ec83087_5791_1_358

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1937 :
    Nat :=
  ec83087_5791_1_1754 ec83087_5791_1_686

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1938 :
    Nat :=
  Nat.add (nat_lit 0) ec83087_5791_1_1902

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1939 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 956965944901293051583135748) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 956965944901293051583135748) ec83087_5791_1_75) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 956965944901293051583135748) ec83087_5791_1_75 (ec83087_5791_1_1601 p) ec83087_5791_1_790

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1940 :
    Nat :=
  ec83087_5791_1_1839 ec83087_5791_1_160

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1941 :
    Nat :=
  Nat.add (nat_lit 0) ec83087_5791_1_1903

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1942 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 998274847679730653841008949929406270800) ec83087_5791_1_1890

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1943 :
    Nat :=
  ec83087_5791_1_1751 ec83087_5791_1_686

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1944 :
    Nat :=
  Nat.add ec83087_5791_1_1196 ec83087_5791_1_1544

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1945 :
    Nat :=
  ec83087_5791_1_1835 ec83087_5791_1_231

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1946 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7986198781437845230728071599436872923200) ec83087_5791_1_1893

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1947 :
    Nat :=
  Nat.add (nat_lit 0) ec83087_5791_1_1911

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1948 :
    Nat :=
  Nat.mul (nat_lit 18446744073709551616) ec83087_5791_1_1888

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1949 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec83087_5791_1_1903

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1950 :
    Nat :=
  ec83087_5791_1_1837 ec83087_5791_1_160

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1951 :
    Nat :=
  ec83087_5791_1_1851 ec83087_5791_1_238

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1952 :
    Nat :=
  Nat.mul (nat_lit 70) ec83087_5791_1_1911

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1953 :
    Nat :=
  ec83087_5791_1_1529 ec83087_5791_1_1258

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1954 :
    Nat :=
  ec83087_5791_1_1843 ec83087_5791_1_231

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1955 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2180764680584627599501775473256350867788480) ec83087_5791_1_1912

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1956 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec83087_5791_1_1902

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1957 :
    Nat :=
  ec83087_5791_1_1804 ec83087_5791_1_358

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1958 :
    Nat :=
  Nat.mul (nat_lit 70) ec83087_5791_1_1902

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1959 :
    Nat :=
  Nat.mul (nat_lit 20) ec83087_5791_1_1892

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1960 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2180688621548613905737599514169592395304960) ec83087_5791_1_1891

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1961 :
    Nat :=
  ec83087_5791_1_1847 ec83087_5791_1_238

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1962 :
    Nat :=
  ec83087_5791_1_1528 ec83087_5791_1_1258

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1964 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 98085409592356419987663645644696289603194880) ec83087_5791_1_1894

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1965 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec83087_5791_1_280 (ec83087_5791_1_1805 p m ν ℓ)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1966 :
    Nat :=
  Nat.mul (nat_lit 18446744073709551616) ec83087_5791_1_1900

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1967 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 98085409592356419987663645644701443563950080) ec83087_5791_1_1897

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1968 :
    Nat :=
  Nat.add ec83087_5791_1_1204 ec83087_5791_1_1559

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1969 :
    Nat :=
  Nat.add ec83087_5791_1_1211 ec83087_5791_1_1569

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1972 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_5791_1_1921 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1973 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5791_1_1942

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1974 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 7487061357597979902589253907693699071)) ec83087_5791_1_1914

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1975 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5791_1_1942

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1976 :
    Nat :=
  ec83087_5791_1_1754 ec83087_5791_1_877

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1977 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2180688621548613905737599514169592395304960) ec83087_5791_1_1960

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1978 :
    Nat :=
  Nat.add ec83087_5791_1_1610 ec83087_5791_1_1185

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1979 :
    Nat :=
  Nat.mul (nat_lit 100) ec83087_5791_1_1943

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1980 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2180764680584627599501775473256350867788480) ec83087_5791_1_1955

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1981 :
    Nat :=
  ec83087_5791_1_1804 ec83087_5791_1_630

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1982 :
    Nat :=
  ec83087_5791_1_1839 ec83087_5791_1_367

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1983 :
    Nat :=
  ec83087_5791_1_1837 ec83087_5791_1_367

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1984 :
    Nat :=
  ec83087_5791_1_1529 ec83087_5791_1_1298

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1985 :
    Nat :=
  ec83087_5791_1_1187 ec83087_5791_1_1625

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1987 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 98085409592356419987663645644696289603194880) ec83087_5791_1_1964

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1988 :
    Nat :=
  ec83087_5791_1_1851 ec83087_5791_1_412

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1989 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 98085409592356419987663645644701443563950080) ec83087_5791_1_1967

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1991 :
    Nat :=
  ec83087_5791_1_1973 (nat_lit 1)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1992 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5791_1_955 (ec83087_5791_1_1614 p) ec83087_5791_1_197

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1993 :
    Nat :=
  ec83087_5791_1_1806 ec83087_5791_1_630

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1994 :
    Nat :=
  Nat.add ec83087_5791_1_1028 ec83087_5791_1_1676

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1995 :
    Nat :=
  ec83087_5791_1_1835 ec83087_5791_1_341

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1996 :
    Nat :=
  Nat.add ec83087_5791_1_1608 ec83087_5791_1_1188

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1997 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7986198781437845230728071599436872923200) ec83087_5791_1_1946

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1998 :
    Nat :=
  Nat.mul (nat_lit 65536) ec83087_5791_1_1953

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1999 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23768448754279301208141808232672993280) ec83087_5791_1_1932

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2000 :
    Nat :=
  ec83087_5791_1_1843 ec83087_5791_1_341

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2001 :
    Nat :=
  ec83087_5791_1_1115 ec83087_5791_1_1662

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2003 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (m : Nat) ↦ ec83087_5791_1_337 (ec83087_5791_1_1833 m)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2005 :
    Nat :=
  ec83087_5791_1_1187 ec83087_5791_1_1648

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2006 :
    Nat :=
  ec83087_5791_1_1751 ec83087_5791_1_877

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2007 :
    Nat :=
  ec83087_5791_1_1975 (nat_lit 1)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2008 :
    Nat :=
  Nat.mul (nat_lit 5) ec83087_5791_1_1937

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2009 :
    Nat :=
  ec83087_5791_1_1847 ec83087_5791_1_412

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2011 :
    Nat :=
  ec83087_5791_1_102 ec83087_5791_1_1968

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2012 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 127999)) ec83087_5791_1_1934

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2013 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) ec83087_5791_1_14) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) ec83087_5791_1_14 ec83087_5791_1_1654 ec83087_5791_1_903

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2014 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 249568711919932663419641796923104952319)) ec83087_5791_1_1941

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2015 :
    Nat :=
  ec83087_5791_1_102 ec83087_5791_1_1944

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2016 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 1996549695359461307357134375384839618559)) ec83087_5791_1_1938

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2017 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 149741227151959598051785078153860218879)) ec83087_5791_1_1947

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2018 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 179753369602640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 179753369602640) ec83087_5791_1_185) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 179753369602640) ec83087_5791_1_185 ec83087_5791_1_1289 ec83087_5791_1_1384

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2019 :
    Nat :=
  ec83087_5791_1_102 ec83087_5791_1_1969

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2020 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23768448754279301208141808232672993280) ec83087_5791_1_1999

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2021 :
    Nat :=
  ec83087_5791_1_1975 ec83087_5791_1_125

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2022 :
    Nat :=
  ec83087_5791_1_1843 ec83087_5791_1_683

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2023 :
    Nat :=
  ec83087_5791_1_1837 ec83087_5791_1_553

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2024 :
    Nat :=
  ec83087_5791_1_1804 ec83087_5791_1_893

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2025 :
    Nat :=
  ec83087_5791_1_1847 ec83087_5791_1_552

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2026 :
    Nat :=
  ec83087_5791_1_1973 ec83087_5791_1_125

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2027 :
    Nat :=
  ec83087_5791_1_1839 ec83087_5791_1_553

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2029 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 98085409592356419987663645644696289603194880) ec83087_5791_1_1987

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2030 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2180688621548613905737599514169592395304960) ec83087_5791_1_1977

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2031 :
    Nat :=
  ec83087_5791_1_1754 ec83087_5791_1_1101

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2032 :
    Nat :=
  Nat.add ec83087_5791_1_1236 ec83087_5791_1_1612

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2033 :
    Nat :=
  ec83087_5791_1_1528 ec83087_5791_1_1374

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2034 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2180764680584627599501775473256350867788480) ec83087_5791_1_1980

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2035 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_5791_1_1992 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2036 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7986198781437845230728071599436872923200) ec83087_5791_1_1997

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2037 :
    Nat :=
  ec83087_5791_1_1806 ec83087_5791_1_893

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2038 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 98085409592356419987663645644701443563950080) ec83087_5791_1_1989

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2039 :
    Nat :=
  ec83087_5791_1_1751 ec83087_5791_1_1101

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2040 :
    Nat :=
  ec83087_5791_1_1529 ec83087_5791_1_1374

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2041 :
    Nat :=
  ec83087_5791_1_1835 ec83087_5791_1_683

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2042 :
    Nat :=
  Nat.add ec83087_5791_1_1148 ec83087_5791_1_1673

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2044 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 52) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 52) (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 52) (nat_lit 1) (ec83087_5791_1_1921 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 52))

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2045 :
    Nat :=
  ec83087_5791_1_1851 ec83087_5791_1_552

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2048 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5791_1_108 (ec83087_5791_1_1992 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2051 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17975337000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17975337000004) ec83087_5791_1_168) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17975337000004) ec83087_5791_1_168 (ec83087_5791_1_363 p) (ec83087_5791_1_1743 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2052 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 737869762948382064680004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 737869762948382064680004) ec83087_5791_1_182) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 737869762948382064680004) ec83087_5791_1_182 (ec83087_5791_1_363 p) (ec83087_5791_1_1755 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2053 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7346224) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7346224) ec83087_5791_1_251) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7346224) ec83087_5791_1_251 (ec83087_5791_1_410 p) (ec83087_5791_1_1750 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2054 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_5791_1_2035 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2056 :
    Nat :=
  ec83087_5791_1_1843 ec83087_5791_1_939

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2057 :
    Nat :=
  Nat.add (nat_lit 0) ec83087_5791_1_2021

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2058 :
    Nat :=
  ec83087_5791_1_1751 ec83087_5791_1_1143

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2059 :
    Nat :=
  Nat.mul (nat_lit 18446744073709551616) ec83087_5791_1_2026

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2060 :
    Nat :=
  ec83087_5791_1_1835 ec83087_5791_1_939

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2061 :
    Nat :=
  Nat.mul (nat_lit 2) ec83087_5791_1_2024

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2062 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) ec83087_5791_1_31) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5791_1_180 (ec83087_5791_1_1301 p) (ec83087_5791_1_1518 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2063 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17763960) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17763960) ec83087_5791_1_170) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17763960) ec83087_5791_1_170 (ec83087_5791_1_1379 p) ec83087_5791_1_1385

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2065 :
    Nat :=
  Nat.add ec83087_5791_1_1235 ec83087_5791_1_1653

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2066 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17874000) ec83087_5791_1_638 ec83087_5791_1_1838

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2067 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2180688621548613905737599514169592395304960) ec83087_5791_1_2030

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2069 :
    Nat :=
  Nat.mul (nat_lit 8) ec83087_5791_1_2023

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2070 :
    Nat :=
  ec83087_5791_1_1528 ec83087_5791_1_1428

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2072 :
    Nat :=
  ec83087_5791_1_1754 ec83087_5791_1_1143

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2073 :
    Nat :=
  ec83087_5791_1_1837 ec83087_5791_1_737

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2074 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec83087_5791_1_2021

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2075 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 98085409592356419987663645644696289603194880) ec83087_5791_1_2029

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2076 :
    Nat :=
  Nat.mul (nat_lit 2) ec83087_5791_1_2022

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2077 :
    Nat :=
  Nat.mul (nat_lit 8) ec83087_5791_1_2045

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2078 :
    Nat :=
  ec83087_5791_1_1851 ec83087_5791_1_802

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2080 :
    Nat :=
  ec83087_5791_1_1973 ec83087_5791_1_233

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2081 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5791_1_329 ec83087_5791_1_280 (ec83087_5791_1_1805 p m ν ℓ)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2082 :
    Nat :=
  Nat.mul (nat_lit 70) ec83087_5791_1_2021

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2084 :
    Nat :=
  ec83087_5791_1_1806 ec83087_5791_1_983

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2085 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7986198781437845230728071599436872923200) ec83087_5791_1_2036

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2086 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 98085409592356419987663645644701443563950080) ec83087_5791_1_2038

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2087 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2180764680584627599501775473256350867788480) ec83087_5791_1_2034

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2088 :
    Nat :=
  ec83087_5791_1_1529 ec83087_5791_1_1428

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2089 :
    Nat :=
  ec83087_5791_1_1804 ec83087_5791_1_983

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2090 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23768448754279301208141808232672993280) ec83087_5791_1_2020

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2091 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5791_1_86 (ec83087_5791_1_1972 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2092 :
    Nat :=
  ec83087_5791_1_1839 ec83087_5791_1_737

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2093 :
    Nat :=
  ec83087_5791_1_1975 ec83087_5791_1_233

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2094 :
    Nat :=
  ec83087_5791_1_1847 ec83087_5791_1_802

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2095 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ Real.log (ec83087_5791_1_2081 p m ν ℓ)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2103 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_5791_1_2048 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2107 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 98085409592356419987663645644696289603194880) ec83087_5791_1_2075

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2108 :
    Nat :=
  ec83087_5791_1_1804 ec83087_5791_1_1147

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2109 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1076) ec83087_5791_1_366 ec83087_5791_1_1927

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2112 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3534095049019097088016) ec83087_5791_1_313 (ec83087_5791_1_1923 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2115 :
    Nat :=
  ec83087_5791_1_1528 ec83087_5791_1_1450

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2118 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2180688621548613905737599514169592395304960) ec83087_5791_1_2067

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2119 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2180764680584627599501775473256350867788480) ec83087_5791_1_2087

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2121 :
    Nat :=
  ec83087_5791_1_1751 ec83087_5791_1_1225

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2122 :
    Nat :=
  ec83087_5791_1_1973 ec83087_5791_1_396

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2124 :
    Nat :=
  ec83087_5791_1_1835 ec83087_5791_1_1072

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2127 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23768448754279301208141808232672993280) ec83087_5791_1_2090

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2131 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1178031683006365700004) ec83087_5791_1_427 (ec83087_5791_1_1918 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2135 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 221360928884514619392016) ec83087_5791_1_342 (ec83087_5791_1_1920 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2136 :
    Nat :=
  ec83087_5791_1_1754 ec83087_5791_1_1225

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2137 :
    Nat :=
  ec83087_5791_1_1851 ec83087_5791_1_1074

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2138 :
    Nat :=
  ec83087_5791_1_1806 ec83087_5791_1_1147

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2139 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7986198781437845230728071599436872923200) ec83087_5791_1_2085

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2140 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 503944) ec83087_5791_1_426 ec83087_5791_1_1915

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2145 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_5791_1_2081 p m ν ℓ)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2146 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 73786976294838206468004) ec83087_5791_1_347 (ec83087_5791_1_1926 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2149 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 11068046444225730970204) ec83087_5791_1_345 (ec83087_5791_1_1916 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2151 :
    Nat :=
  ec83087_5791_1_1839 ec83087_5791_1_1071

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2153 :
    Nat :=
  ec83087_5791_1_1529 ec83087_5791_1_1450

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2155 :
    Nat :=
  ec83087_5791_1_1837 ec83087_5791_1_1071

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2156 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7253554917687775048236426855004) ec83087_5791_1_387 (ec83087_5791_1_1924 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2158 :
    Nat :=
  ec83087_5791_1_1843 ec83087_5791_1_1072

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2160 :
    Nat :=
  ec83087_5791_1_1847 ec83087_5791_1_1074

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2161 :
    Nat :=
  ec83087_5791_1_1975 ec83087_5791_1_396

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2162 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 5) (ec83087_5791_1_2081 p m ν ℓ)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2164 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 98085409592356419987663645644701443563950080) ec83087_5791_1_2086

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2167 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 155768910509734579711761634688802989539328) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 155768910509734579711761634688802989539328) ec83087_5791_1_128) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 155768910509734579711761634688802989539328) ec83087_5791_1_128 (ec83087_5791_1_1805 p m ν ℓ) ec83087_5791_1_854

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2173 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7839465020631392678532536598528) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7839465020631392678532536598528) ec83087_5791_1_29) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7839465020631392678532536598528) ec83087_5791_1_29 (ec83087_5791_1_1805 p m ν ℓ) ec83087_5791_1_838

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2176 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 155768910509734579711761634688923248623616) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 155768910509734579711761634688923248623616) ec83087_5791_1_11) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 155768910509734579711761634688923248623616) ec83087_5791_1_11 (ec83087_5791_1_1805 p m ν ℓ) ec83087_5791_1_839

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2180 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 31357860082525570714130158977024) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 31357860082525570714130158977024) ec83087_5791_1_100) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 31357860082525570714130158977024) ec83087_5791_1_100 (ec83087_5791_1_1805 p m ν ℓ) ec83087_5791_1_901

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2183 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 249568711919932663419641796923106851839)) ec83087_5791_1_2057

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2184 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_5791_1_2145 p m ν ℓ)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2185 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7986198781437845230728071599436872923200) ec83087_5791_1_2139

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2186 :
    Nat :=
  ec83087_5791_1_1847 ec83087_5791_1_1120

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2187 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23768448754279301208141808232672993280) ec83087_5791_1_2127

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2188 :
    Nat :=
  ec83087_5791_1_1806 ec83087_5791_1_1228

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2189 :
    Nat :=
  ec83087_5791_1_1837 ec83087_5791_1_1140

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2191 :
    Nat :=
  ec83087_5791_1_1973 ec83087_5791_1_660

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2192 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 5) (ec83087_5791_1_2145 p m ν ℓ)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2193 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec83087_5791_1_72) :=
  fun (m : Nat) ↦ ec83087_5791_1_246 (ec83087_5791_1_1526 m) ec83087_5791_1_1386

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2194 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 98085409592356419987663645644701443563950080) ec83087_5791_1_2164

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2195 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec83087_5791_1_2145 p m ν ℓ)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2196 :
    Nat :=
  Nat.mul (nat_lit 100) ec83087_5791_1_2158

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2197 :
    Nat :=
  ec83087_5791_1_1804 ec83087_5791_1_1228

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2199 :
    Nat :=
  Nat.mul (nat_lit 4) ec83087_5791_1_2151

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2200 :
    Nat :=
  ec83087_5791_1_1975 ec83087_5791_1_660

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2201 :
    Nat :=
  Nat.mul (nat_lit 5) ec83087_5791_1_2124

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2202 :
    Nat :=
  ec83087_5791_1_1851 ec83087_5791_1_1120

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2203 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec83087_5791_1_2145 p m ν ℓ)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2204 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2180688621548613905737599514169592395304960) ec83087_5791_1_2118

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2205 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2180764680584627599501775473256350867788480) ec83087_5791_1_2119

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2207 :
    Nat :=
  Nat.mul (nat_lit 100) ec83087_5791_1_2137

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2208 :
    Nat :=
  Nat.mul (nat_lit 65536) ec83087_5791_1_2108

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2209 :
    Nat :=
  ec83087_5791_1_1843 ec83087_5791_1_1134

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2210 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 8) (ec83087_5791_1_2145 p m ν ℓ)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2211 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec83087_5791_1_227 ec83087_5791_1_2013

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2212 :
    Nat :=
  ec83087_5791_1_1751 ec83087_5791_1_1265

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2213 :
    Nat :=
  Nat.mul (nat_lit 100) ec83087_5791_1_2155

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2214 :
    Nat :=
  ec83087_5791_1_1754 ec83087_5791_1_1265

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2215 :
    Nat :=
  Nat.mul (nat_lit 4) ec83087_5791_1_2160

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2216 :
    Nat :=
  ec83087_5791_1_1839 ec83087_5791_1_1140

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2217 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 98085409592356419987663645644696289603194880) ec83087_5791_1_2107

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2218 :
    Nat :=
  ec83087_5791_1_1835 ec83087_5791_1_1134

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2220 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → Real → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_5791_1_2184 p m ν ℓ)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2222 :
    Nat :=
  ec83087_5791_1_1843 ec83087_5791_1_1231

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2223 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (ec83087_5791_1_2184 p m ν ℓ)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2224 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec83087_5791_1_2184 p m ν ℓ)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2225 :
    Nat :=
  ec83087_5791_1_1835 ec83087_5791_1_1231

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2226 :
    Nat :=
  Nat.mul (nat_lit 65536) ec83087_5791_1_2212

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2227 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7986198781437845230728071599436872923200) ec83087_5791_1_2185

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2228 :
    Nat :=
  ec83087_5791_1_1839 ec83087_5791_1_1203

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2229 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 98085409592356419987663645644696289603194880) ec83087_5791_1_2217

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2230 :
    Nat :=
  Nat.mul (nat_lit 8) ec83087_5791_1_2191

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2231 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2180764680584627599501775473256350867788480) ec83087_5791_1_2205

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2232 :
    Nat :=
  ec83087_5791_1_1837 ec83087_5791_1_1203

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2233 :
    Nat :=
  ec83087_5791_1_1754 ec83087_5791_1_1293

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2234 :
    Nat :=
  ec83087_5791_1_1851 ec83087_5791_1_1214

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2235 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2180688621548613905737599514169592395304960) ec83087_5791_1_2204

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2236 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5791_1_64 (ec83087_5791_1_2103 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8))

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2237 :
    Nat :=
  ec83087_5791_1_1804 ec83087_5791_1_1266

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2238 :
    Nat :=
  ec83087_5791_1_1975 ec83087_5791_1_842

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2239 :
    Nat :=
  ec83087_5791_1_1751 ec83087_5791_1_1293

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2240 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23768448754279301208141808232672993280) ec83087_5791_1_2187

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2241 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 98085409592356419987663645644701443563950080) ec83087_5791_1_2194

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2242 :
    Nat :=
  ec83087_5791_1_1806 ec83087_5791_1_1266

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2243 :
    Nat :=
  ec83087_5791_1_1847 ec83087_5791_1_1214

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2244 :
    Nat :=
  ec83087_5791_1_1973 ec83087_5791_1_842

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2246 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5791_1_334 (ec83087_5791_1_2062 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2249 :
    Nat :=
  ec83087_5791_1_1851 ec83087_5791_1_1254

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2252 :
    Nat :=
  ec83087_5791_1_1754 ec83087_5791_1_1335

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2255 :
    Nat :=
  ec83087_5791_1_1837 ec83087_5791_1_1275

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2257 :
    Nat :=
  ec83087_5791_1_1973 ec83087_5791_1_1011

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2258 :
    Nat :=
  Nat.mul (nat_lit 1000) ec83087_5791_1_2239

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2259 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7986198781437845230728071599436872923200) ec83087_5791_1_2227

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2261 :
    Nat :=
  ec83087_5791_1_1751 ec83087_5791_1_1335

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2262 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 98085409592356419987663645644696289603194880) ec83087_5791_1_2229

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2263 :
    Nat :=
  ec83087_5791_1_1806 ec83087_5791_1_1297

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2264 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7253555139048703932751046246412) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7253555139048703932751046246412) ec83087_5791_1_209) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7253555139048703932751046246412) ec83087_5791_1_209 (ec83087_5791_1_1601 p) (ec83087_5791_1_1322 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2265 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 98085409592356419987663645644701443563950080) ec83087_5791_1_2241

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2266 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23768448754279301208141808232672993280) ec83087_5791_1_2240

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2267 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2180688621548613905737599514169592395304960) ec83087_5791_1_2235

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2268 :
    Nat :=
  ec83087_5791_1_1804 ec83087_5791_1_1297

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2270 :
    Nat :=
  ec83087_5791_1_1847 ec83087_5791_1_1254

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2272 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14602141493244828057612) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14602141493244828057612) ec83087_5791_1_173) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14602141493244828057612) ec83087_5791_1_173 (ec83087_5791_1_1601 p) (ec83087_5791_1_1351 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2273 :
    Nat :=
  ec83087_5791_1_1975 ec83087_5791_1_1011

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2274 :
    Nat :=
  Nat.mul (nat_lit 65536) ec83087_5791_1_2237

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2275 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 737869762948382064680004) ec83087_5791_1_408 (ec83087_5791_1_2052 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2277 :
    Nat :=
  Nat.mul (nat_lit 150) ec83087_5791_1_2239

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2278 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2180764680584627599501775473256350867788480) ec83087_5791_1_2231

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2281 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7346224) ec83087_5791_1_349 (ec83087_5791_1_2053 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2282 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17975337000004) ec83087_5791_1_353 (ec83087_5791_1_2051 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2283 :
    Nat :=
  ec83087_5791_1_1843 ec83087_5791_1_1241

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2284 :
    Nat :=
  ec83087_5791_1_1839 ec83087_5791_1_1275

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2285 :
    Nat :=
  ec83087_5791_1_1835 ec83087_5791_1_1241

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2287 :
    Nat :=
  ec83087_5791_1_958 ec83087_5791_1_2005

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2292 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_5791_1_2081 p m ν ℓ) ec83087_5791_1_451

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2295 :
    Nat :=
  ec83087_5791_1_1115 ec83087_5791_1_1985

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2297 :
    Nat :=
  ec83087_5791_1_1839 ec83087_5791_1_1307

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2298 :
    Nat :=
  Nat.mul (nat_lit 65536) ec83087_5791_1_2255

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2299 :
    Nat :=
  ec83087_5791_1_1847 ec83087_5791_1_1286

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2300 :
    Nat :=
  ec83087_5791_1_1806 ec83087_5791_1_1358

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2303 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2180764680584627599501775473256350867788480) ec83087_5791_1_2278

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2306 :
    Nat :=
  ec83087_5791_1_1751 ec83087_5791_1_1425

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2307 :
    Nat :=
  ec83087_5791_1_1851 ec83087_5791_1_1286

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2308 :
    Nat :=
  ec83087_5791_1_1804 ec83087_5791_1_1358

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2310 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) ec83087_5791_1_207) :=
  ec83087_5791_1_1867 ec83087_5791_1_1280

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2311 :
    Nat :=
  Nat.mul (nat_lit 65536) ec83087_5791_1_2283

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2312 :
    Nat :=
  ec83087_5791_1_1975 ec83087_5791_1_1156

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2314 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7986198781437845230728071599436872923200) ec83087_5791_1_2259

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2315 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 31357860082525570714130158977024) ec83087_5791_1_228 (ec83087_5791_1_2180 p m ν ℓ)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2316 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2180688621548613905737599514169592395304960) ec83087_5791_1_2267

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2317 :
    Nat :=
  ec83087_5791_1_1843 ec83087_5791_1_1306

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2318 :
    Nat :=
  Nat.mul (nat_lit 406) ec83087_5791_1_2273

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2319 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7839465020631392678532536598528) ec83087_5791_1_217 (ec83087_5791_1_2173 p m ν ℓ)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2320 :
    Nat :=
  Nat.mul (nat_lit 65536) ec83087_5791_1_2249

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2321 :
    Nat :=
  ec83087_5791_1_1754 ec83087_5791_1_1425

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2322 :
    Nat :=
  Nat.mul (nat_lit 100) ec83087_5791_1_2257

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2323 :
    Nat :=
  ec83087_5791_1_1837 ec83087_5791_1_1307

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2324 :
    Nat :=
  Nat.mul (nat_lit 10000) ec83087_5791_1_2261

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2325 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 98085409592356419987663645644701443563950080) ec83087_5791_1_2265

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2326 :
    Nat :=
  ec83087_5791_1_1835 ec83087_5791_1_1306

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2331 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23768448754279301208141808232672993280) ec83087_5791_1_2266

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2333 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 98085409592356419987663645644696289603194880) ec83087_5791_1_2262

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2335 :
    Nat :=
  ec83087_5791_1_1973 ec83087_5791_1_1156

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2336 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 155768910509734579711761634688923248623616) ec83087_5791_1_202 (ec83087_5791_1_2176 p m ν ℓ)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2337 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 155768910509734579711761634688802989539328) ec83087_5791_1_165 (ec83087_5791_1_2167 p m ν ℓ)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2338 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2180764680584627599501775473256350867788480) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2180764680584627599501775473256350867788480) ec83087_5791_1_235) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2180764680584627599501775473256350867788480) ec83087_5791_1_235 (ec83087_5791_1_1379 p) ec83087_5791_1_1641

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2339 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5791_1_2314

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2340 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5791_1_2331

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2341 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_5791_1_2145 p m ν ℓ) ec83087_5791_1_451

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2342 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5791_1_2314

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2343 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5791_1_2331

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2346 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5791_1_2316

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2349 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5791_1_2316

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2353 :
    Nat :=
  ec83087_5791_1_2339 (nat_lit 1)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2354 :
    Nat :=
  ec83087_5791_1_1751 ec83087_5791_1_1473

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2355 :
    Nat :=
  Nat.add ec83087_5791_1_1251 ec83087_5791_1_1913

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2356 :
    Nat :=
  ec83087_5791_1_1754 ec83087_5791_1_1473

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2357 :
    Nat :=
  ec83087_5791_1_2346 (nat_lit 1)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2358 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 98085409592356419987663645644696289603194880) ec83087_5791_1_2333

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2359 :
    Nat :=
  ec83087_5791_1_1837 ec83087_5791_1_1331

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2360 :
    Nat :=
  ec83087_5791_1_1843 ec83087_5791_1_1353

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2362 :
    Nat :=
  ec83087_5791_1_2343 (nat_lit 1)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2363 :
    Nat :=
  ec83087_5791_1_1847 ec83087_5791_1_1340

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2364 :
    Nat :=
  Nat.mul (nat_lit 10000) ec83087_5791_1_2308

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2365 :
    Nat :=
  ec83087_5791_1_1806 ec83087_5791_1_1420

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2366 :
    Nat :=
  ec83087_5791_1_1804 ec83087_5791_1_1420

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2369 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2180764680584627599501775473256350867788480) ec83087_5791_1_2303

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2370 :
    Nat :=
  ec83087_5791_1_1975 ec83087_5791_1_1209

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2371 :
    Nat :=
  ec83087_5791_1_1839 ec83087_5791_1_1331

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2372 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 98085409592356419987663645644701443563950080) ec83087_5791_1_2325

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2373 :
    Nat :=
  ec83087_5791_1_2342 (nat_lit 1)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2374 :
    Nat :=
  ec83087_5791_1_2349 (nat_lit 1)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2375 :
    Nat :=
  ec83087_5791_1_1973 ec83087_5791_1_1209

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2376 :
    Nat :=
  ec83087_5791_1_2340 (nat_lit 1)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2377 :
    Nat :=
  ec83087_5791_1_1851 ec83087_5791_1_1340

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2378 :
    Nat :=
  ec83087_5791_1_1835 ec83087_5791_1_1353

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2379 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_5791_1_1845 p m ν ℓ) ec83087_5791_1_1365

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2380 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) ec83087_5791_1_207) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5791_1_1867 (ec83087_5791_1_1327 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2381 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2180688621548613905737599514169592395304960) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2180688621548613905737599514169592395304960) ec83087_5791_1_200) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2180688621548613905737599514169592395304960) ec83087_5791_1_200 ec83087_5791_1_1289 (ec83087_5791_1_1745 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2382 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 23768448754279301208141808232672993280) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23768448754279301208141808232672993280) ec83087_5791_1_215) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 23768448754279301208141808232672993280) ec83087_5791_1_215 (ec83087_5791_1_1379 p) ec83087_5791_1_1674

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2383 :
    Nat :=
  ec83087_5791_1_1837 ec83087_5791_1_1414

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2384 :
    Nat :=
  Nat.mul (nat_lit 18446744073709551616) ec83087_5791_1_2357

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2385 :
    Nat :=
  ec83087_5791_1_1806 ec83087_5791_1_1472

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2386 :
    Nat :=
  ec83087_5791_1_2342 ec83087_5791_1_52

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2387 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 98085409592356419987663645644696289603194880) ec83087_5791_1_2358

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2388 :
    Nat :=
  ec83087_5791_1_1839 ec83087_5791_1_1414

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2389 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec83087_5791_1_2374

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2390 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1178031683010822148) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1178031683010822148) ec83087_5791_1_234) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1178031683010822148) ec83087_5791_1_234 (ec83087_5791_1_1381 p) (ec83087_5791_1_1701 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2391 :
    Nat :=
  Nat.mul (nat_lit 1000) ec83087_5791_1_2366

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2392 :
    Nat :=
  Nat.add (nat_lit 0) ec83087_5791_1_2374

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2394 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 98085409592356419987663645644701443563950080) ec83087_5791_1_2372

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2395 :
    Nat :=
  ec83087_5791_1_2349 ec83087_5791_1_121

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2396 :
    Nat :=
  ec83087_5791_1_1843 ec83087_5791_1_1398

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2397 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec83087_5791_1_2362

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2398 :
    Nat :=
  ec83087_5791_1_2339 ec83087_5791_1_52

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2399 :
    Nat :=
  ec83087_5791_1_1975 ec83087_5791_1_1276

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2400 :
    Nat :=
  ec83087_5791_1_2340 ec83087_5791_1_97

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2401 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48357032784585166988247302148) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48357032784585166988247302148) ec83087_5791_1_177) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 48357032784585166988247302148) ec83087_5791_1_177 (ec83087_5791_1_1381 p) (ec83087_5791_1_1702 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2402 :
    Nat :=
  Nat.mul (nat_lit 70) ec83087_5791_1_2374

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2403 :
    Nat :=
  Nat.add ec83087_5791_1_1596 ec83087_5791_1_1634

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2404 :
    Nat :=
  ec83087_5791_1_2346 ec83087_5791_1_121

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2405 :
    Nat :=
  ec83087_5791_1_1751 ec83087_5791_1_1508

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2406 :
    Nat :=
  Nat.mul (nat_lit 18446744073709551616) ec83087_5791_1_2376

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2407 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 115327369472) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 115327369472) ec83087_5791_1_214) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 115327369472) ec83087_5791_1_214 (ec83087_5791_1_1379 p) (ec83087_5791_1_1696 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2408 :
    Nat :=
  ec83087_5791_1_1847 ec83087_5791_1_1410

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2409 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2180764680584627599501775473256350867788480) ec83087_5791_1_2369

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2410 :
    Nat :=
  Nat.mul (nat_lit 70) ec83087_5791_1_2362

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2411 :
    Nat :=
  Nat.mul (nat_lit 3) ec83087_5791_1_2354

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2412 :
    Nat :=
  Nat.mul (nat_lit 10000) ec83087_5791_1_2359

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2413 :
    Nat :=
  Nat.add (nat_lit 0) ec83087_5791_1_2362

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2414 :
    Nat :=
  ec83087_5791_1_2343 ec83087_5791_1_97

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2415 :
    Nat :=
  ec83087_5791_1_1851 ec83087_5791_1_1410

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2416 :
    Nat :=
  ec83087_5791_1_1835 ec83087_5791_1_1398

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2417 :
    Nat :=
  Nat.mul (nat_lit 10000) ec83087_5791_1_2377

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2418 :
    Nat :=
  Nat.mul (nat_lit 10000) ec83087_5791_1_2360

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2419 :
    Nat :=
  ec83087_5791_1_1973 ec83087_5791_1_1276

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2420 :
    Nat :=
  Nat.add ec83087_5791_1_1617 ec83087_5791_1_1605

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2421 :
    Nat :=
  Nat.mul (nat_lit 150) ec83087_5791_1_2366

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2422 :
    Nat :=
  ec83087_5791_1_1804 ec83087_5791_1_1472

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2423 :
    Nat :=
  ec83087_5791_1_1754 ec83087_5791_1_1508

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2425 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec83087_5791_1_172) :=
  fun (m : Nat) ↦ ec83087_5791_1_317 (ec83087_5791_1_144 m) (ec83087_5791_1_2193 m)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2426 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6338253001141147008514342539257448800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6338253001141147008514342539257448800) ec83087_5791_1_253) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6338253001141147008514342539257448800) ec83087_5791_1_253 (ec83087_5791_1_1316 p) (ec83087_5791_1_1768 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2427 :
    Nat :=
  ec83087_5791_1_2343 ec83087_5791_1_215

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2428 :
    Nat :=
  Nat.mul (nat_lit 406) ec83087_5791_1_2414

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2429 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7839465020631392678532536598536) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7839465020631392678532536598536) ec83087_5791_1_88) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7839465020631392678532536598536) ec83087_5791_1_88 (ec83087_5791_1_2081 p m ν ℓ) ec83087_5791_1_756

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2430 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec83087_5791_1_72) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5791_1_246 (ec83087_5791_1_2081 p m ν ℓ) ec83087_5791_1_786

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2432 :
    Nat :=
  ec83087_5791_1_1804 ec83087_5791_1_1515

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2433 :
    Nat :=
  ec83087_5791_1_2342 ec83087_5791_1_240

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2434 :
    Nat :=
  ec83087_5791_1_1835 ec83087_5791_1_1455

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2435 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 31357860082525570714130158977032) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 31357860082525570714130158977032) ec83087_5791_1_37) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 31357860082525570714130158977032) ec83087_5791_1_37 (ec83087_5791_1_2081 p m ν ℓ) ec83087_5791_1_879

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2436 :
    Nat :=
  Nat.mul (nat_lit 150) ec83087_5791_1_2415

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2437 :
    Nat :=
  ec83087_5791_1_1847 ec83087_5791_1_1448

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2439 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec83087_5791_1_2398

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2440 :
    Nat :=
  ec83087_5791_1_2339 ec83087_5791_1_240

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2442 :
    Nat :=
  Nat.mul (nat_lit 70) ec83087_5791_1_2398

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2443 :
    Nat :=
  Nat.mul (nat_lit 65536) ec83087_5791_1_2404

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2444 :
    Nat :=
  ec83087_5791_1_1806 ec83087_5791_1_1515

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2445 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 155768910509734579711761634688923270905876) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 155768910509734579711761634688923270905876) ec83087_5791_1_67) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 155768910509734579711761634688923270905876) ec83087_5791_1_67 (ec83087_5791_1_2081 p m ν ℓ) ec83087_5791_1_750

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2446 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2180764680584627599501775473256350867788480) ec83087_5791_1_2409

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2447 :
    Nat :=
  Nat.mul (nat_lit 1000) ec83087_5791_1_2383

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2449 :
    Nat :=
  ec83087_5791_1_1837 ec83087_5791_1_1464

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2450 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 98085409592356419987663645644701443563950080) ec83087_5791_1_2394

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2451 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 98085409592356419987663645644696289603194880) ec83087_5791_1_2387

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2452 :
    Nat :=
  Nat.mul (nat_lit 1) ec83087_5791_1_2414

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2453 :
    Nat :=
  ec83087_5791_1_2346 ec83087_5791_1_200

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2455 :
    Nat :=
  Nat.mul (nat_lit 150) ec83087_5791_1_2383

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2456 :
    Nat :=
  ec83087_5791_1_1843 ec83087_5791_1_1455

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2457 :
    Nat :=
  Nat.mul (nat_lit 65536) ec83087_5791_1_2419

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2458 :
    Nat :=
  ec83087_5791_1_1754 ec83087_5791_1_1571

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2459 :
    Nat :=
  ec83087_5791_1_1975 ec83087_5791_1_1292

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2460 :
    Nat :=
  Nat.mul (nat_lit 18446744073709551616) ec83087_5791_1_2386

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2461 :
    Nat :=
  Nat.mul (nat_lit 1000) ec83087_5791_1_2415

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2463 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 155768910509734579711761634688803011821588) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 155768910509734579711761634688803011821588) ec83087_5791_1_62) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 155768910509734579711761634688803011821588) ec83087_5791_1_62 (ec83087_5791_1_2081 p m ν ℓ) ec83087_5791_1_832

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2464 :
    Nat :=
  Nat.add (nat_lit 0) ec83087_5791_1_2398

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2465 :
    Nat :=
  Nat.mul (nat_lit 100) ec83087_5791_1_2400

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2466 :
    Nat :=
  ec83087_5791_1_1751 ec83087_5791_1_1571

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2467 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 155768910509734579711761634688923248623656) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 155768910509734579711761634688923248623656) ec83087_5791_1_107) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 155768910509734579711761634688923248623656) ec83087_5791_1_107 (ec83087_5791_1_2081 p m ν ℓ) ec83087_5791_1_788

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2468 :
    Nat :=
  Nat.mul (nat_lit 150) ec83087_5791_1_2396

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2469 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec83087_5791_1_79) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5791_1_245 (ec83087_5791_1_2081 p m ν ℓ) ec83087_5791_1_773

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2470 :
    Nat :=
  ec83087_5791_1_2340 ec83087_5791_1_215

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2471 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7839465020631392678532541054980) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7839465020631392678532541054980) ec83087_5791_1_46) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7839465020631392678532541054980) ec83087_5791_1_46 (ec83087_5791_1_2081 p m ν ℓ) ec83087_5791_1_887

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2472 :
    Nat :=
  ec83087_5791_1_1839 ec83087_5791_1_1464

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2473 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 155768910509734579711761634688802989539368) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 155768910509734579711761634688802989539368) ec83087_5791_1_3) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 155768910509734579711761634688802989539368) ec83087_5791_1_3 (ec83087_5791_1_2081 p m ν ℓ) ec83087_5791_1_890

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2474 :
    Nat :=
  Nat.mul (nat_lit 1000) ec83087_5791_1_2396

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2476 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 31357860082525570714130163433476) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 31357860082525570714130163433476) ec83087_5791_1_105) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 31357860082525570714130163433476) ec83087_5791_1_105 (ec83087_5791_1_2081 p m ν ℓ) ec83087_5791_1_833

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2477 :
    Nat :=
  ec83087_5791_1_1851 ec83087_5791_1_1448

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2478 :
    Nat :=
  ec83087_5791_1_1973 ec83087_5791_1_1292

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2479 :
    Nat :=
  ec83087_5791_1_2349 ec83087_5791_1_200

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2482 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 5942112188569825301068536805357646847)) ec83087_5791_1_2413

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2484 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) ec83087_5791_1_212) :=
  fun (m : Nat) ↦ ec83087_5791_1_402 (ec83087_5791_1_1526 m) ec83087_5791_1_1633

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2485 :
    Nat :=
  ec83087_5791_1_49 ec83087_5791_1_2420

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2486 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 545172155387153476345688111500895615023615)) ec83087_5791_1_2392

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2487 :
    Nat :=
  ec83087_5791_1_49 ec83087_5791_1_2403

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2488 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2180764680584627599501775473256350867788480) ec83087_5791_1_2446

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2489 :
    Nat :=
  ec83087_5791_1_1751 ec83087_5791_1_1592

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2490 :
    Nat :=
  ec83087_5791_1_1843 ec83087_5791_1_1512

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2491 :
    Nat :=
  Nat.add ec83087_5791_1_1732 ec83087_5791_1_1587

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2492 :
    Nat :=
  ec83087_5791_1_1975 ec83087_5791_1_1354

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2493 :
    Nat :=
  ec83087_5791_1_2340 ec83087_5791_1_416

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2494 :
    Nat :=
  ec83087_5791_1_1804 ec83087_5791_1_1550

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2495 :
    Nat :=
  Nat.mul (nat_lit 65536) ec83087_5791_1_2470

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2496 :
    Nat :=
  ec83087_5791_1_2342 ec83087_5791_1_364

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2497 :
    Nat :=
  Nat.mul (nat_lit 406) ec83087_5791_1_2479

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2498 :
    Nat :=
  ec83087_5791_1_1847 ec83087_5791_1_1520

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2499 :
    Nat :=
  ec83087_5791_1_1806 ec83087_5791_1_1550

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2501 :
    Nat :=
  ec83087_5791_1_1754 ec83087_5791_1_1592

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2502 :
    Nat :=
  Nat.mul (nat_lit 100) ec83087_5791_1_2453

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2503 :
    Nat :=
  ec83087_5791_1_2349 ec83087_5791_1_428

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2504 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 98085409592356419987663645644701443563950080) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 98085409592356419987663645644701443563950080) ec83087_5791_1_21) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 98085409592356419987663645644701443563950080) ec83087_5791_1_21 (ec83087_5791_1_2145 p m ν ℓ) ec83087_5791_1_782

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2505 :
    Nat :=
  ec83087_5791_1_2339 ec83087_5791_1_364

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2507 :
    Nat :=
  ec83087_5791_1_1839 ec83087_5791_1_1514

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2508 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 956965944901293051578679332) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 956965944901293051578679332) ec83087_5791_1_6) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 956965944901293051578679332) ec83087_5791_1_6 (ec83087_5791_1_2145 p m ν ℓ) ec83087_5791_1_844

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2509 :
    Nat :=
  ec83087_5791_1_1973 ec83087_5791_1_1354

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2510 :
    Nat :=
  Nat.mul (nat_lit 3) ec83087_5791_1_2432

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2511 :
    Nat :=
  Nat.mul (nat_lit 10) ec83087_5791_1_2466

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2512 :
    Nat :=
  ec83087_5791_1_1837 ec83087_5791_1_1514

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2513 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4753689895926958609367725668037820456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4753689895926958609367725668037820456) ec83087_5791_1_87) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4753689895926958609367725668037820456) ec83087_5791_1_87 (ec83087_5791_1_2145 p m ν ℓ) ec83087_5791_1_846

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2514 :
    Nat :=
  Nat.mul (nat_lit 8) ec83087_5791_1_2433

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2516 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4753689895926958609367725668041490472) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4753689895926958609367725668041490472) ec83087_5791_1_8) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4753689895926958609367725668041490472) ec83087_5791_1_8 (ec83087_5791_1_2145 p m ν ℓ) ec83087_5791_1_830

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2517 :
    Nat :=
  ec83087_5791_1_1851 ec83087_5791_1_1520

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2518 :
    Nat :=
  Nat.mul (nat_lit 2) ec83087_5791_1_2479

end

end OAI.NumberTheory.ABC.Effective.Fold
end
end


