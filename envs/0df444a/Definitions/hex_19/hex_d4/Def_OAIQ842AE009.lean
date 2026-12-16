-- Prove2me | Definitions.hex_19.hex_d4.Def_OAIQ842AE009
-- name    : OAIQ842AE009
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T01:22:06.339527+00:00
-- url     : https://prove2.me/theorems/19d4db3a-4674-5b7a-ada2-a7439c7be67c
-- title:
--   Definitions bundle OAIQ842AE009 of the split of OpenAI, The abc conjecture
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.ABC.Effective.log_radical_bound`, `OAI.NumberTheory.ABC.Effective.explicit_abc_bound`, `OAI.NumberTheory.ABC.Effective.strict_cutoff`, `OAI.NumberTheory.ABC.Effective.optimal_multiplier`, `OAI.NumberTheory.ABC.Effective.primrec_maximizers` and `OAI.NumberTheory.ABC.Effective.primrec_optimum`, carved from OpenAI's openai/math development (OpenAI, *The abc conjecture*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 3431 declarations of OpenAI's Lean: 3431 definitions. The definitions and types are `OAI.NumberTheory.ABC.Effective.Fold.Plan.Path`, `OAI.NumberTheory.ABC.Effective.Fold.Plan.cost`, `OAI.NumberTheory.ABC.Effective.Fold.Plan.ec41470_1924_1_0`, `OAI.NumberTheory.ABC.Effective.Fold.Plan.ec41470_1924_1_10`, `OAI.NumberTheory.ABC.Effective.Fold.Plan.ec41470_1924_1_113`, `OAI.NumberTheory.ABC.Effective.Fold.Plan.ec41470_1924_1_12`, `OAI.NumberTheory.ABC.Effective.Fold.Plan.ec41470_1924_1_15`, `OAI.NumberTheory.ABC.Effective.Fold.Plan.ec41470_1924_1_19`, `OAI.NumberTheory.ABC.Effective.Fold.Plan.ec41470_1924_1_2`, `OAI.NumberTheory.ABC.Effective.Fold.Plan.ec41470_1924_1_20`, `OAI.NumberTheory.ABC.Effective.Fold.Plan.ec41470_1924_1_21`, `OAI.NumberTheory.ABC.Effective.Fold.Plan.ec41470_1924_1_22`, `OAI.NumberTheory.ABC.Effective.Fold.Plan.ec41470_1924_1_23`, `OAI.NumberTheory.ABC.Effective.Fold.Plan.ec41470_1924_1_24`, `OAI.NumberTheory.ABC.Effective.Fold.Plan.ec41470_1924_1_25`, `OAI.NumberTheory.ABC.Effective.Fold.Plan.ec41470_1924_1_26`, `OAI.NumberTheory.ABC.Effective.Fold.Plan.ec41470_1924_1_27`, `OAI.NumberTheory.ABC.Effective.Fold.Plan.ec41470_1924_1_28`, `OAI.NumberTheory.ABC.Effective.Fold.Plan.ec41470_1924_1_29`, `OAI.NumberTheory.ABC.Effective.Fold.Plan.ec41470_1924_1_31`, `OAI.NumberTheory.ABC.Effective.Fold.Plan.ec41470_1924_1_32`, `OAI.NumberTheory.ABC.Effective.Fold.Plan.ec41470_1924_1_33`, `OAI.NumberTheory.ABC.Effective.Fold.Plan.ec41470_1924_1_34`, `OAI.NumberTheory.ABC.Effective.Fold.Plan.ec41470_1924_1_38`, `OAI.NumberTheory.ABC.Effective.Fold.Plan.ec41470_1924_1_39`, `OAI.NumberTheory.ABC.Effective.Fold.Plan.ec41470_1924_1_40`, `OAI.NumberTheory.ABC.Effective.Fold.Plan.ec41470_1924_1_41`, `OAI.NumberTheory.ABC.Effective.Fold.Plan.ec41470_1924_1_42`, `OAI.NumberTheory.ABC.Effective.Fold.Plan.ec41470_1924_1_44`, `OAI.NumberTheory.ABC.Effective.Fold.Plan.ec41470_1924_1_45`, `OAI.NumberTheory.ABC.Effective.Fold.Plan.ec41470_1924_1_46`, `OAI.NumberTheory.ABC.Effective.Fold.Plan.ec41470_1924_1_47`, `OAI.NumberTheory.ABC.Effective.Fold.Plan.ec41470_1924_1_48`, `OAI.NumberTheory.ABC.Effective.Fold.Plan.ec41470_1924_1_49`, `OAI.NumberTheory.ABC.Effective.Fold.Plan.ec41470_1924_1_50`, `OAI.NumberTheory.ABC.Effective.Fold.Plan.ec41470_1924_1_51`, `OAI.NumberTheory.ABC.Effective.Fold.Plan.ec41470_1924_1_54`, `OAI.NumberTheory.ABC.Effective.Fold.Plan.ec41470_1924_1_55`, `OAI.NumberTheory.ABC.Effective.Fold.Plan.ec41470_1924_1_56`, `OAI.NumberTheory.ABC.Effective.Fold.Plan.ec41470_1924_1_57` and 3391 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`ABC_Effective_Fold_CongruenceBridge`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ABC/Effective/Fold/CongruenceBridge.lean), [`ABC_Effective_Fold_NetworkConstruction`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ABC/Effective/Fold/NetworkConstruction.lean).
--
--   **Imports.** It imports the bundles `OAIQ842AE004` and `OAIQ842AE005` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ842AE013`, `OAIQ842AE014` and `OAIQ842AE020`; the statements `OAI_NumberTheory_ABC_Effective_Fold_Plan_ec41470_3400_1_3725`, `OAI.NumberTheory.ABC.Effective.Fold.Plan.ec41470_3400_1_3725_q842`, `OAI_NumberTheory_ABC_Effective_Fold_Plan_ec41470_3400_1_3731`, `OAI.NumberTheory.ABC.Effective.Fold.Plan.ec41470_3400_1_3731_q842`, `OAI_NumberTheory_ABC_Effective_Fold_Plan_ec41470_3400_1_3733`, `OAI.NumberTheory.ABC.Effective.Fold.Plan.ec41470_3400_1_3733_q842`, `OAI_NumberTheory_ABC_Effective_Fold_Plan_ec41470_3400_1_3737`, `OAI.NumberTheory.ABC.Effective.Fold.Plan.ec41470_3400_1_3737_q842`, `OAI_NumberTheory_ABC_Effective_Fold_Plan_ec41470_3400_1_3749`, `OAI.NumberTheory.ABC.Effective.Fold.Plan.ec41470_3400_1_3749_q842`, `OAI_NumberTheory_ABC_Effective_Fold_Plan_ec41470_3400_1g1_4081`, `OAI.NumberTheory.ABC.Effective.Fold.Plan.ec41470_3400_1g1_4081_q842`, `OAI_NumberTheory_ABC_Effective_Fold_Plan_ec41470_3400_1g1_4092`, `OAI.NumberTheory.ABC.Effective.Fold.Plan.ec41470_3400_1g1_4092_q842`, `OAI_NumberTheory_ABC_Effective_Fold_Plan_ec41470_3400_1g1_4093`, `OAI.NumberTheory.ABC.Effective.Fold.Plan.ec41470_3400_1g1_4093_q842`, `OAI_NumberTheory_ABC_Effective_Fold_Plan_leg`, `OAI.NumberTheory.ABC.Effective.Fold.Plan.leg_q842`, `OAI_NumberTheory_ABC_Effective_Fold_Plan_paths` and `OAI.NumberTheory.ABC.Effective.Fold.Plan.paths_q842`; the proofs of `OAI_NumberTheory_ABC_Effective_Fold_Plan_ec41470_3400_1_3725`, `OAI.NumberTheory.ABC.Effective.Fold.Plan.ec41470_3400_1_3725_q842`, `OAI_NumberTheory_ABC_Effective_Fold_Plan_ec41470_3400_1_3731`, `OAI.NumberTheory.ABC.Effective.Fold.Plan.ec41470_3400_1_3731_q842`, `OAI_NumberTheory_ABC_Effective_Fold_Plan_ec41470_3400_1_3733`, `OAI.NumberTheory.ABC.Effective.Fold.Plan.ec41470_3400_1_3733_q842`, `OAI_NumberTheory_ABC_Effective_Fold_Plan_ec41470_3400_1_3737`, `OAI.NumberTheory.ABC.Effective.Fold.Plan.ec41470_3400_1_3737_q842`, `OAI_NumberTheory_ABC_Effective_Fold_Plan_ec41470_3400_1_3749` and `OAI.NumberTheory.ABC.Effective.Fold.Plan.ec41470_3400_1_3749_q842`.
-- source:
--   OpenAI, The abc conjecture, OpenAI Math Release, December 11, 2026, https://github.com/openai/math (result family 383; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/The-abc-conjecture-December-11-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/NumberTheory at commit 0a7d702

import Lean
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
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
import Mathlib.Data.Fintype.Card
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
import Definitions.hex_26.hex_e5.Def_OAIQ842AE004
import Definitions.hex_d6.hex_3d.Def_OAIQ842AE005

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
@[reducible] noncomputable def ec83087_5791_1_1270 :
    Real :=
  @OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1289 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec83087_5791_1_1270

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1321 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 406) ec83087_5791_1_1289

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1323 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64) ec83087_5791_1_1289

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1324 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec83087_5791_1_1289

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1339 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec83087_5791_1_1289

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1345 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec83087_5791_1_1289

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1348 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) ec83087_5791_1_1289

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1356 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 5) ec83087_5791_1_1289

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1359 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec83087_5791_1_1289

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1365 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec83087_5791_1_1289

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1367 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) ec83087_5791_1_1289

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1380 :
    Nat → Real :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec83087_5791_1_1270 (ec83087_5791_1_144 m)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1526 :
    Nat → Real :=
  fun (m : Nat) ↦ ec83087_5791_1_329 ec83087_5791_1_1270 (ec83087_5791_1_144 m)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1572 :
    Nat → Real → Real :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_5791_1_1526 m)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1574 :
    Nat → Real :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_5791_1_1526 m)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1576 :
    Real :=
  ec83087_5791_1_563 ec83087_5791_1_1323

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1727 :
    Nat → Int → Real :=
  fun (m : Nat) (t : Int) ↦ ec83087_5791_1_1572 m (ec83087_5791_1_457 t)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1876 :
    Nat → Int → Real :=
  fun (m : Nat) (t : Int) ↦ ec83087_5791_1_329 (ec83087_5791_1_1526 m) (ec83087_5791_1_457 t)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1886 :
    Nat → Int → Real :=
  fun (m : Nat) (t : Int) ↦ Real.log (ec83087_5791_1_1876 m t)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1889 :
    Nat → Int → Real :=
  fun (m : Nat) (t : Int) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_5791_1_1876 m t)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1963 :
    Nat → Int → Real :=
  fun (m : Nat) (t : Int) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_5791_1_1889 m t)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2002 :
    Nat → Int → Real :=
  fun (m : Nat) (t : Int) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec83087_5791_1_1963 m t)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2050 :
    Nat → Int → Real → Real :=
  fun (m : Nat) (t : Int) ↦ ec83087_5791_1_393 (ec83087_5791_1_1889 m t)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2097 :
    Nat → Nat → Int → Real :=
  fun (m ν : Nat) (t : Int) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_5791_1_289 ν) (ec83087_5791_1_1963 m t)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2100 :
    Nat → Int → Real :=
  fun (m : Nat) (t : Int) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_5791_1_1889 m t) ec83087_5791_1_451

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2168 :
    Nat → Nat → Int → Real :=
  fun (m ν : Nat) (t : Int) ↦ ec83087_5791_1_736 ν (ec83087_5791_1_1889 m t)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2219 :
    Nat → Nat → Int → Real :=
  fun (m ν : Nat) (t : Int) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_5791_1_2168 m ν t)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2221 :
    Nat → Int → Real :=
  fun (m : Nat) (t : Int) ↦ ec83087_5791_1_2050 m t ec83087_5791_1_280

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2334 :
    Nat → Nat → Int → Real → Real :=
  fun (m ν : Nat) (t : Int) ↦ ec83087_5791_1_393 (ec83087_5791_1_2168 m ν t)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2367 :
    Nat → Nat → Int → Real :=
  fun (m ν : Nat) (t : Int) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_5791_1_2219 m ν t) (ec83087_5791_1_262 m)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2393 :
    Nat → Nat → Int → Real :=
  fun (m ν : Nat) (t : Int) ↦ ec83087_5791_1_2334 m ν t (ec83087_5791_1_144 m)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2431 :
    Nat → Nat → Int → Real :=
  fun (m ν : Nat) (t : Int) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 16) (ec83087_5791_1_2393 m ν t)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2438 :
    Nat → Nat → Int → Real :=
  fun (m ν : Nat) (t : Int) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 12) (ec83087_5791_1_2393 m ν t)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2448 :
    Nat → Nat → Int → Real :=
  fun (m ν : Nat) (t : Int) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (ec83087_5791_1_2393 m ν t)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2454 :
    Nat → Nat → Int → Real :=
  fun (m ν : Nat) (t : Int) ↦ ec83087_5791_1_736 ν (ec83087_5791_1_2221 m t)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2462 :
    Nat → Nat → Int → Real :=
  fun (m ν : Nat) (t : Int) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_5791_1_2393 m ν t)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2475 :
    Nat → Nat → Int → Real :=
  fun (m ν : Nat) (t : Int) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 32) (ec83087_5791_1_2393 m ν t)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2483 :
    Nat → Nat → Int → Real → Real :=
  fun (m ν : Nat) (t : Int) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_5791_1_2462 m ν t)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2500 :
    Nat → Nat → Int → Real :=
  fun (m ν : Nat) (t : Int) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec83087_5791_1_2462 m ν t)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2515 :
    Nat → Nat → Int → Real :=
  fun (m ν : Nat) (t : Int) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec83087_5791_1_2462 m ν t)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2607 :
    Nat → Nat → Int → Real :=
  fun (m ν : Nat) (t : Int) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_5791_1_2393 m ν t) ec83087_5791_1_451

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2884 :
    Nat → Nat → Int → Real :=
  fun (m ν : Nat) (t : Int) ↦ ec83087_5791_1_393 (ec83087_5791_1_1772 m ν) (ec83087_5791_1_1886 m t)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2910 :
    Nat → Nat → Int → Real :=
  fun (m ν : Nat) (t : Int) ↦ ec83087_5791_1_2483 m ν t ec83087_5791_1_1356

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2913 :
    Nat → Nat → Int → Real :=
  fun (m ν : Nat) (t : Int) ↦ ec83087_5791_1_2483 m ν t ec83087_5791_1_1348

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2925 :
    Nat → Nat → Int → Real :=
  fun (m ν : Nat) (t : Int) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_5791_1_2884 m ν t)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_2959 :
    Nat → Int → Real :=
  fun (m : Nat) (t : Int) ↦ ec83087_5791_1_2050 m t (ec83087_5791_1_1816 m)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3103 :
    Nat → Nat → Int → Real :=
  fun (m ν : Nat) (t : Int) ↦ ec83087_5791_1_736 ν (ec83087_5791_1_2959 m t)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_8776 :
    Nat → Int → Real :=
  fun (m : Nat) (t : Int) ↦ ec83087_5791_1_1876 m t

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_8781 :
    Nat → Int → Real :=
  fun (m : Nat) (t : Int) ↦ ec83087_5791_1_1889 m t

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_8791 :
    Nat → Nat → Int → Real :=
  fun (m ν : Nat) (t : Int) ↦ ec83087_5791_1_2515 m ν t

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_8792 :
    Nat → Nat → Int → Real :=
  fun (m ν : Nat) (t : Int) ↦ ec83087_5791_1_2393 m ν t

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_8793 :
    Nat → Nat → Int → Real :=
  fun (m ν : Nat) (t : Int) ↦ ec83087_5791_1_2168 m ν t

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_8801 :
    Nat → Nat → Int → Real :=
  fun (m ν : Nat) (t : Int) ↦ ec83087_5791_1_2462 m ν t

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_8802 :
    Nat → Nat → Int → Real :=
  fun (m ν : Nat) (t : Int) ↦ ec83087_5791_1_2884 m ν t

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_8965 :
    Nat → Int → Real :=
  fun (m : Nat) (t : Int) ↦ ec83087_5791_1_8781 m t

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_8967 :
    Nat → Int → Real :=
  fun (m : Nat) (t : Int) ↦ ec83087_5791_1_8776 m t

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_8974 :
    Nat → Nat → Int → Real :=
  fun (m ν : Nat) (t : Int) ↦ ec83087_5791_1_8801 m ν t

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_8979 :
    Nat → Nat → Int → Real :=
  fun (m ν : Nat) (t : Int) ↦ ec83087_5791_1_8791 m ν t

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_8980 :
    Nat → Nat → Int → Real :=
  fun (m ν : Nat) (t : Int) ↦ ec83087_5791_1_8802 m ν t

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_8981 :
    Nat → Nat → Int → Real :=
  fun (m ν : Nat) (t : Int) ↦ ec83087_5791_1_8792 m ν t

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_8985 :
    Nat → Nat → Int → Real :=
  fun (m ν : Nat) (t : Int) ↦ ec83087_5791_1_8793 m ν t

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_9127 :
    Nat → Int → Real :=
  fun (m : Nat) (t : Int) ↦ ec83087_5791_1_8967 m t

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_9129 :
    Nat → Int → Real :=
  fun (m : Nat) (t : Int) ↦ ec83087_5791_1_8965 m t

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_9134 :
    Nat → Nat → Int → Real :=
  fun (m ν : Nat) (t : Int) ↦ ec83087_5791_1_8980 m ν t

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_9135 :
    Nat → Nat → Int → Real :=
  fun (m ν : Nat) (t : Int) ↦ ec83087_5791_1_8981 m ν t

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_9169 :
    Nat → Int → Real :=
  fun (m : Nat) (t : Int) ↦ ec83087_5791_1_9129 m t

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_9175 :
    Nat → Int → Real :=
  fun (m : Nat) (t : Int) ↦ ec83087_5791_1_9127 m t

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_85 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_340 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_368 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec83087_6347_1_340

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_376 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64) ec83087_6347_1_340

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_377 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 8) ec83087_6347_1_340

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_378 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec83087_6347_1_340

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_381 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec83087_6347_1_340

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_382 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec83087_6347_1_340

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_507 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec83087_6347_1_133 ec83087_6347_1_376

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6711_1_249 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6711_1_255 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec83087_6711_1_249

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6711_1_257 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 5) ec83087_6711_1_249

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6711_1_262 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec83087_6711_1_249

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6711_1_267 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64) ec83087_6711_1_249

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6711_1_329 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec83087_6711_1_86 ec83087_6711_1_267

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6711_1g1_325 :
    Real :=
  @OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6711_1g1_348 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec83087_6711_1g1_325

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6711_1g1_383 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec83087_6711_1g1_348

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6711_1g1_386 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64) ec83087_6711_1g1_348

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6711_1g1_388 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec83087_6711_1g1_348

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6711_1g1_393 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec83087_6711_1g1_348

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6711_1g1_394 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) ec83087_6711_1g1_348

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6711_1g1_395 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec83087_6711_1g1_348

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6711_1g1_483 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec83087_6711_1g1_131 ec83087_6711_1g1_386

end

@[reducible] noncomputable def ec83087_7351_1g2_249 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))

@[reducible] noncomputable def ec83087_7351_1g2_252 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec83087_7351_1g2_249

@[reducible] noncomputable def ec83087_7351_1g2_254 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec83087_7351_1g2_249

@[reducible] noncomputable def ec83087_7351_1g4_73 :
    Real :=
  @OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))

@[reducible] noncomputable def ec83087_7351_1g4_76 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec83087_7351_1g4_73

@[reducible] noncomputable def ec83087_7351_1g5_70 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))

@[reducible] noncomputable def ec83087_7667_1_58 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))

end OAI.NumberTheory.ABC.Effective.Fold
end
end

section
-- module Solutions.OAIQ842AE.ABC_Effective_Fold_NetworkConstruction
attribute [-instance] _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.NumberTheory.ABC.Effective.Fold

open ABC Decoder Transport Real

namespace Plan

noncomputable section

-- Costs as in `CanExpand`.
def cost (p : Params) (A B : ℝ) : p.Label → ℝ :=
  labelCost (p.q * B * exp A) (p.q * p.X ^ 610)

def leak (p : Params) (A : ℝ) : ℝ :=
  2 * exp (-A / (64 * p.s))

variable {p : Params} (r : Plan p) {P : PacketSys (G p.s ℤ)} (b : Pad p P r.pad)

abbrev Path (A B : ℝ) (d : ℕ) : Prop :=
  Routing.Shuttle b.routing (fun g : Box p.s A => g.val) (fun g : Box p.s B => g.val)
    (cost p A B) (leak p A) d

-- A leg out of the hub, given expansions to the pad and far scales.
@[reducible] noncomputable def ec41470_1924_1_0 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → OAI.NumberTheory.ABC.Effective.Fold.Plan p → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ @OAI.NumberTheory.ABC.Effective.Fold.Plan.far p r

@[reducible] noncomputable def ec41470_1924_1_2 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 264) (nat_lit 1)

@[reducible] noncomputable def ec41470_1924_1_7 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.k p)

@[reducible] noncomputable def ec41470_1924_1_8 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 264) ec41470_1924_1_2

@[reducible] noncomputable def ec41470_1924_1_10 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 264) ec41470_1924_1_8

@[reducible] noncomputable def ec41470_1924_1_12 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_1924_1_3 (ec41470_1924_1_7 p)

@[reducible] noncomputable def ec41470_1924_1_15 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 264) ec41470_1924_1_10

@[reducible] noncomputable def ec41470_1924_1_19 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 264) ec41470_1924_1_15

@[reducible] noncomputable def ec41470_1924_1_20 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 264) ec41470_1924_1_19

@[reducible] noncomputable def ec41470_1924_1_21 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_1924_1_20

@[reducible] noncomputable def ec41470_1924_1_22 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_1924_1_20

@[reducible] noncomputable def ec41470_1924_1_23 :
    Nat :=
  ec41470_1924_1_21 (nat_lit 1)

@[reducible] noncomputable def ec41470_1924_1_24 :
    OAI.NumberTheory.ABC.Effective.Params → Real → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_1924_1_11 (ec41470_1924_1_12 p)

@[reducible] noncomputable def ec41470_1924_1_25 :
    Nat :=
  ec41470_1924_1_22 (nat_lit 1)

@[reducible] noncomputable def ec41470_1924_1_26 :
    Nat :=
  ec41470_1924_1_22 ec41470_1924_1_2

@[reducible] noncomputable def ec41470_1924_1_27 :
    Nat :=
  ec41470_1924_1_21 ec41470_1924_1_2

@[reducible] noncomputable def ec41470_1924_1_28 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_1924_1_24 p (OAI.NumberTheory.ABC.Effective.Params.H p)

@[reducible] noncomputable def ec41470_1924_1_29 :
    Nat :=
  Nat.mul (nat_lit 2) ec41470_1924_1_25

@[reducible] noncomputable def ec41470_1924_1_31 :
    Nat :=
  ec41470_1924_1_22 ec41470_1924_1_8

@[reducible] noncomputable def ec41470_1924_1_32 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (ec41470_1924_1_28 p)

@[reducible] noncomputable def ec41470_1924_1_33 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (ec41470_1924_1_28 p)

@[reducible] noncomputable def ec41470_1924_1_34 :
    Nat :=
  ec41470_1924_1_21 ec41470_1924_1_8

@[reducible] noncomputable def ec41470_1924_1_38 :
    Nat :=
  ec41470_1924_1_22 ec41470_1924_1_10

@[reducible] noncomputable def ec41470_1924_1_39 :
    Nat :=
  Nat.mul (nat_lit 2) ec41470_1924_1_31

@[reducible] noncomputable def ec41470_1924_1_40 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_1924_1_24 p ec41470_1924_1_9

@[reducible] noncomputable def ec41470_1924_1_41 :
    Nat :=
  ec41470_1924_1_21 ec41470_1924_1_10

@[reducible] noncomputable def ec41470_1924_1_42 :
    Nat → Nat :=
  Nat.add ec41470_1924_1_41

@[reducible] noncomputable def ec41470_1924_1_44 :
    Nat :=
  ec41470_1924_1_22 ec41470_1924_1_15

@[reducible] noncomputable def ec41470_1924_1_45 :
    Nat :=
  ec41470_1924_1_21 ec41470_1924_1_15

@[reducible] noncomputable def ec41470_1924_1_46 :
    Nat :=
  ec41470_1924_1_21 ec41470_1924_1_19

@[reducible] noncomputable def ec41470_1924_1_47 :
    Nat :=
  ec41470_1924_1_22 ec41470_1924_1_19

@[reducible] noncomputable def ec41470_1924_1_48 :
    Nat :=
  Nat.mul (nat_lit 3) ec41470_1924_1_47

@[reducible] noncomputable def ec41470_1924_1_49 :
    Nat :=
  Nat.mul (nat_lit 10) ec41470_1924_1_46

@[reducible] noncomputable def ec41470_1924_1_50 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_1924_1_11 ec41470_1924_1_36 (OAI.NumberTheory.ABC.Effective.Params.H p)

@[reducible] noncomputable def ec41470_1924_1_51 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_1924_1_11 ec41470_1924_1_37 (OAI.NumberTheory.ABC.Effective.Params.H p)

@[reducible] noncomputable def ec41470_1924_1_54 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → OAI.NumberTheory.ABC.Effective.Fold.Plan p → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_1924_1_14 (ec41470_1924_1_0 p r) ec41470_1924_1_35

@[reducible] noncomputable def ec41470_1924_1_55 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → OAI.NumberTheory.ABC.Effective.Fold.Plan p → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_1924_1_11 (ec41470_1924_1_0 p r) ec41470_1924_1_43

@[reducible] noncomputable def ec41470_1924_1_56 :
    Nat :=
  Nat.add ec41470_1924_1_23 ec41470_1924_1_26

@[reducible] noncomputable def ec41470_1924_1_57 :
    OAI.NumberTheory.ABC.Effective.Params → Real → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_1924_1_11 (ec41470_1924_1_51 p)

@[reducible] noncomputable def ec41470_1924_1_58 :
    OAI.NumberTheory.ABC.Effective.Params → Real → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_1924_1_11 (ec41470_1924_1_50 p)

@[reducible] noncomputable def ec41470_1924_1_59 :
    Nat :=
  ec41470_1924_1_1 ec41470_1924_1_56

@[reducible] noncomputable def ec41470_1924_1_60 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → OAI.NumberTheory.ABC.Effective.Fold.Plan p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 264) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 264) (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 264) (nat_lit 1) (ec41470_1924_1_55 p r) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 264))

@[reducible] noncomputable def ec41470_1924_1_61 :
    Nat :=
  ec41470_1924_1_42 ec41470_1924_1_29

@[reducible] noncomputable def ec41470_1924_1_62 :
    Nat :=
  Nat.add ec41470_1924_1_34 ec41470_1924_1_38

@[reducible] noncomputable def ec41470_1924_1_63 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_1924_1_57 p ec41470_1924_1_9

@[reducible] noncomputable def ec41470_1924_1_64 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_1924_1_58 p ec41470_1924_1_9

@[reducible] noncomputable def ec41470_1924_1_65 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 4)) ec41470_1924_1_61

@[reducible] noncomputable def ec41470_1924_1_66 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_1924_1_14 (ec41470_1924_1_51 p) (ec41470_1924_1_7 p)

@[reducible] noncomputable def ec41470_1924_1_67 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_1924_1_14 (ec41470_1924_1_50 p) (ec41470_1924_1_7 p)

@[reducible] noncomputable def ec41470_1924_1_68 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_1924_1_58 p (ec41470_1924_1_12 p)

@[reducible] noncomputable def ec41470_1924_1_69 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_1924_1_57 p (ec41470_1924_1_12 p)

@[reducible] noncomputable def ec41470_1924_1_70 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 6)) ec41470_1924_1_62

@[reducible] noncomputable def ec41470_1924_1_71 :
    Nat :=
  Nat.add ec41470_1924_1_45 ec41470_1924_1_39

@[reducible] noncomputable def ec41470_1924_1_72 :
    Nat :=
  ec41470_1924_1_42 ec41470_1924_1_44

@[reducible] noncomputable def ec41470_1924_1_73 :
    Nat :=
  Nat.add ec41470_1924_1_27 ec41470_1924_1_48

@[reducible] noncomputable def ec41470_1924_1_74 :
    Nat :=
  Nat.add ec41470_1924_1_49 ec41470_1924_1_31

@[reducible] noncomputable def ec41470_1924_1_75 :
    Nat :=
  ec41470_1924_1_4 ec41470_1924_1_71

@[reducible] noncomputable def ec41470_1924_1_76 :
    Nat :=
  ec41470_1924_1_1 ec41470_1924_1_73

@[reducible] noncomputable def ec41470_1924_1_77 :
    Nat :=
  ec41470_1924_1_4 ec41470_1924_1_72

@[reducible] noncomputable def ec41470_1924_1_78 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 2)) ec41470_1924_1_74

@[reducible] noncomputable def ec41470_1924_1_79 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_1924_1_57 p (ec41470_1924_1_40 p)

@[reducible] noncomputable def ec41470_1924_1_80 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_1924_1_24 p (ec41470_1924_1_64 p)

@[reducible] noncomputable def ec41470_1924_1_81 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_1924_1_11 ec41470_1924_1_35 (ec41470_1924_1_66 p)

@[reducible] noncomputable def ec41470_1924_1_82 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → OAI.NumberTheory.ABC.Effective.Fold.Plan p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 264) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 264) ec41470_1924_1_2) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 264) ec41470_1924_1_2 (ec41470_1924_1_68 p) (ec41470_1924_1_60 p r)

@[reducible] noncomputable def ec41470_1924_1_83 :
    Nat :=
  Nat.add ec41470_1924_1_59 ec41470_1924_1_75

@[reducible] noncomputable def ec41470_1924_1_84 :
    Nat :=
  Nat.add ec41470_1924_1_65 ec41470_1924_1_76

@[reducible] noncomputable def ec41470_1924_1_85 :
    Nat :=
  Nat.add ec41470_1924_1_70 ec41470_1924_1_77

@[reducible] noncomputable def ec41470_1924_1_86 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → OAI.NumberTheory.ABC.Effective.Fold.Plan p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 264) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 264) ec41470_1924_1_8) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 264) ec41470_1924_1_8 (ec41470_1924_1_69 p) (ec41470_1924_1_82 p r)

@[reducible] noncomputable def ec41470_1924_1_87 :
    Nat :=
  Nat.add ec41470_1924_1_78 ec41470_1924_1_85

@[reducible] noncomputable def ec41470_1924_1_88 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → OAI.NumberTheory.ABC.Effective.Fold.Plan p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 264) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 264) ec41470_1924_1_10) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 264) ec41470_1924_1_10 (ec41470_1924_1_0 p r) (ec41470_1924_1_86 p r)

@[reducible] noncomputable def ec41470_1924_1_89 :
    Nat :=
  Nat.add ec41470_1924_1_83 ec41470_1924_1_84

@[reducible] noncomputable def ec41470_1924_1_90 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → OAI.NumberTheory.ABC.Effective.Fold.Plan p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 264) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 264) ec41470_1924_1_15) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 264) ec41470_1924_1_15 (ec41470_1924_1_81 p) (ec41470_1924_1_88 p r)

@[reducible] noncomputable def ec41470_1924_1_91 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → OAI.NumberTheory.ABC.Effective.Fold.Plan p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 264) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 264) ec41470_1924_1_19) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 264) ec41470_1924_1_19 (ec41470_1924_1_28 p) (ec41470_1924_1_90 p r)

@[reducible] noncomputable def ec41470_1924_1_94 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → OAI.NumberTheory.ABC.Effective.Fold.Plan p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 264) ec41470_1924_1_20 (ec41470_1924_1_91 p r)

@[reducible] noncomputable def ec41470_1924_1_113 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → OAI.NumberTheory.ABC.Effective.Fold.Plan p → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_1924_1_55 p r

@[reducible] noncomputable def ec41470_2000_1_1 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → OAI.NumberTheory.ABC.Effective.Fold.Plan p → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ @OAI.NumberTheory.ABC.Effective.Fold.Plan.far p r

@[reducible] noncomputable def ec41470_2000_1_2 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2114139587521598222256452) (nat_lit 1)

@[reducible] noncomputable def ec41470_2000_1_6 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) (nat_lit 1)

@[reducible] noncomputable def ec41470_2000_1_8 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) (nat_lit 1)

@[reducible] noncomputable def ec41470_2000_1_14 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.ABC.Effective.Params.X p)

@[reducible] noncomputable def ec41470_2000_1_18 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.ABC.Effective.Params.H p)

@[reducible] noncomputable def ec41470_2000_1_20 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) ec41470_2000_1_8

@[reducible] noncomputable def ec41470_2000_1_24 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_2000_1_0 (OAI.NumberTheory.ABC.Effective.Params.k p)

@[reducible] noncomputable def ec41470_2000_1_25 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) ec41470_2000_1_6

@[reducible] noncomputable def ec41470_2000_1_28 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_2000_1_0 (OAI.NumberTheory.ABC.Effective.Params.s p)

@[reducible] noncomputable def ec41470_2000_1_29 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2114139587521598222256452) ec41470_2000_1_2

@[reducible] noncomputable def ec41470_2000_1_31 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → OAI.NumberTheory.ABC.Effective.Fold.Plan p → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_2000_1_1 p r)

@[reducible] noncomputable def ec41470_2000_1_32 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_2000_1_25

@[reducible] noncomputable def ec41470_2000_1_36 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_2000_1_20

@[reducible] noncomputable def ec41470_2000_1_37 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_2000_1_25

@[reducible] noncomputable def ec41470_2000_1_38 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_2000_1_20

@[reducible] noncomputable def ec41470_2000_1_39 :
    Nat :=
  ec41470_2000_1_37 (nat_lit 1)

@[reducible] noncomputable def ec41470_2000_1_40 :
    Nat :=
  ec41470_2000_1_36 (nat_lit 1)

@[reducible] noncomputable def ec41470_2000_1_41 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_2000_1_28 p)

@[reducible] noncomputable def ec41470_2000_1_42 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2114139587521598222256452) ec41470_2000_1_29

@[reducible] noncomputable def ec41470_2000_1_43 :
    Nat :=
  ec41470_2000_1_32 (nat_lit 1)

@[reducible] noncomputable def ec41470_2000_1_47 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_2000_1_24 p)

@[reducible] noncomputable def ec41470_2000_1_48 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @Inv.inv Real Real.instInv (ec41470_2000_1_24 p)

@[reducible] noncomputable def ec41470_2000_1_50 :
    Nat :=
  ec41470_2000_1_38 ec41470_2000_1_8

@[reducible] noncomputable def ec41470_2000_1_51 :
    Nat :=
  ec41470_2000_1_32 ec41470_2000_1_6

@[reducible] noncomputable def ec41470_2000_1_52 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2114139587521598222256452) ec41470_2000_1_42

@[reducible] noncomputable def ec41470_2000_1_53 :
    Nat :=
  ec41470_2000_1_36 ec41470_2000_1_8

@[reducible] noncomputable def ec41470_2000_1_54 :
    Nat :=
  Nat.mul (nat_lit 10000000000) ec41470_2000_1_39

@[reducible] noncomputable def ec41470_2000_1_55 :
    Nat :=
  Nat.add (nat_lit 0) ec41470_2000_1_43

@[reducible] noncomputable def ec41470_2000_1_56 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_2000_1_48 p)

@[reducible] noncomputable def ec41470_2000_1_57 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) (nat_lit 1) ec41470_2000_1_34 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004))

@[reducible] noncomputable def ec41470_2000_1_58 :
    Nat :=
  Nat.mul (nat_lit 10) ec41470_2000_1_50

@[reducible] noncomputable def ec41470_2000_1_59 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2114139587521598222256452) ec41470_2000_1_52

@[reducible] noncomputable def ec41470_2000_1_60 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2114139587521598222256452) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2114139587521598222256452) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2114139587521598222256452) (nat_lit 1) ec41470_2000_1_34 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2114139587521598222256452))

@[reducible] noncomputable def ec41470_2000_1_61 :
    Nat :=
  Nat.add (nat_lit 0) ec41470_2000_1_53

@[reducible] noncomputable def ec41470_2000_1_63 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 9999999999)) ec41470_2000_1_55

@[reducible] noncomputable def ec41470_2000_1_65 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2114139587521598222256452) ec41470_2000_1_59

@[reducible] noncomputable def ec41470_2000_1_66 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 9)) ec41470_2000_1_61

@[reducible] noncomputable def ec41470_2000_1_67 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2114139587521598222256452) ec41470_2000_1_65

@[reducible] noncomputable def ec41470_2000_1_68 :
    OAI.NumberTheory.ABC.Effective.Params → Nat → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_2000_1_62 (ec41470_2000_1_28 p)

@[reducible] noncomputable def ec41470_2000_1_69 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2114139587521598222256452) ec41470_2000_1_67

@[reducible] noncomputable def ec41470_2000_1_70 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_2000_1_62 (OAI.NumberTheory.ABC.Effective.Params.X p) ec41470_2000_1_26

@[reducible] noncomputable def ec41470_2000_1_71 :
    Nat :=
  Nat.add ec41470_2000_1_54 ec41470_2000_1_51

@[reducible] noncomputable def ec41470_2000_1_72 :
    Nat :=
  Nat.add ec41470_2000_1_58 ec41470_2000_1_40

@[reducible] noncomputable def ec41470_2000_1_73 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2114139587521598222256452) ec41470_2000_1_69

@[reducible] noncomputable def ec41470_2000_1_75 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_2000_1_70 p)

@[reducible] noncomputable def ec41470_2000_1_76 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2114139587521598222256452) ec41470_2000_1_73

@[reducible] noncomputable def ec41470_2000_1_77 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))

@[reducible] noncomputable def ec41470_2000_1_78 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_2000_1_62 (ec41470_2000_1_24 p) ec41470_2000_1_22

@[reducible] noncomputable def ec41470_2000_1_79 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_2000_1_68 p ec41470_2000_1_23

@[reducible] noncomputable def ec41470_2000_1_80 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_2000_1_68 p ec41470_2000_1_30

@[reducible] noncomputable def ec41470_2000_1_81 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ Real.exp (ec41470_2000_1_78 p)

@[reducible] noncomputable def ec41470_2000_1_82 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2114139587521598222256452) ec41470_2000_1_76

@[reducible] noncomputable def ec41470_2000_1_85 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ Real.exp (ec41470_2000_1_80 p)

@[reducible] noncomputable def ec41470_2000_1_88 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_2000_1_80 p)

@[reducible] noncomputable def ec41470_2000_1_89 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_2000_1_78 p)

@[reducible] noncomputable def ec41470_2000_1_90 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_2000_1_79 p)

@[reducible] noncomputable def ec41470_2000_1_91 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2114139587521598222256452) ec41470_2000_1_82

@[reducible] noncomputable def ec41470_2000_1_92 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_2000_1_85 p)

@[reducible] noncomputable def ec41470_2000_1_93 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_2000_1_81 p)

@[reducible] noncomputable def ec41470_2000_1_95 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2114139587521598222256452) ec41470_2000_1_91

@[reducible] noncomputable def ec41470_2000_1_96 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_2000_1_46 ec41470_2000_1_74 (OAI.NumberTheory.ABC.Effective.Params.H p)

@[reducible] noncomputable def ec41470_2000_1_97 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2114139587521598222256452) ec41470_2000_1_95

@[reducible] noncomputable def ec41470_2000_1_99 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_2000_1_96 p)

@[reducible] noncomputable def ec41470_2000_1_100 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2114139587521598222256452) ec41470_2000_1_97

@[reducible] noncomputable def ec41470_2000_1_101 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2114139587521598222256452) ec41470_2000_1_100

@[reducible] noncomputable def ec41470_2000_1_102 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) (nat_lit 1) (ec41470_2000_1_96 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 44))

@[reducible] noncomputable def ec41470_2000_1_103 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2114139587521598222256452) ec41470_2000_1_101

@[reducible] noncomputable def ec41470_2000_1_105 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2114139587521598222256452) ec41470_2000_1_103

@[reducible] noncomputable def ec41470_2000_1_108 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2114139587521598222256452) ec41470_2000_1_105

@[reducible] noncomputable def ec41470_2000_1_109 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) ec41470_2000_1_8) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) ec41470_2000_1_8 (OAI.NumberTheory.ABC.Effective.Params.H p) (ec41470_2000_1_102 p)

@[reducible] noncomputable def ec41470_2000_1_110 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2114139587521598222256452) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2114139587521598222256452) ec41470_2000_1_2) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2114139587521598222256452) ec41470_2000_1_2 (ec41470_2000_1_92 p) ec41470_2000_1_60

@[reducible] noncomputable def ec41470_2000_1_111 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2114139587521598222256452) ec41470_2000_1_108

@[reducible] noncomputable def ec41470_2000_1_112 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2114139587521598222256452) ec41470_2000_1_111

@[reducible] noncomputable def ec41470_2000_1_113 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_2000_1_46 (ec41470_2000_1_96 p) (ec41470_2000_1_48 p)

@[reducible] noncomputable def ec41470_2000_1_114 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_2000_1_113 p)

@[reducible] noncomputable def ec41470_2000_1_115 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2114139587521598222256452) ec41470_2000_1_112

@[reducible] noncomputable def ec41470_2000_1_117 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44) ec41470_2000_1_20 (ec41470_2000_1_109 p)

@[reducible] noncomputable def ec41470_2000_1_120 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2114139587521598222256452) ec41470_2000_1_115

@[reducible] noncomputable def ec41470_2000_1_121 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2114139587521598222256452) ec41470_2000_1_120

@[reducible] noncomputable def ec41470_2000_1_122 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_2000_1_121

@[reducible] noncomputable def ec41470_2000_1_123 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_2000_1_121

@[reducible] noncomputable def ec41470_2000_1_124 :
    Nat :=
  ec41470_2000_1_122 (nat_lit 1)

@[reducible] noncomputable def ec41470_2000_1_125 :
    Nat :=
  ec41470_2000_1_123 (nat_lit 1)

@[reducible] noncomputable def ec41470_2000_1_126 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) ec41470_2000_1_6) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) ec41470_2000_1_6 ec41470_2000_1_104 ec41470_2000_1_57

@[reducible] noncomputable def ec41470_2000_1_127 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2114139587521598222256452) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2114139587521598222256452) ec41470_2000_1_29) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2114139587521598222256452) ec41470_2000_1_29 ec41470_2000_1_17 (ec41470_2000_1_110 p)

@[reducible] noncomputable def ec41470_2000_1_128 :
    Nat :=
  ec41470_2000_1_123 ec41470_2000_1_2

@[reducible] noncomputable def ec41470_2000_1_129 :
    Nat :=
  ec41470_2000_1_122 ec41470_2000_1_2

@[reducible] noncomputable def ec41470_2000_1_130 :
    Nat :=
  Nat.mul (nat_lit 69) ec41470_2000_1_124

@[reducible] noncomputable def ec41470_2000_1_131 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec41470_2000_1_125

@[reducible] noncomputable def ec41470_2000_1_132 :
    Nat :=
  Nat.add (nat_lit 0) ec41470_2000_1_125

@[reducible] noncomputable def ec41470_2000_1_133 :
    Nat :=
  ec41470_2000_1_122 ec41470_2000_1_29

@[reducible] noncomputable def ec41470_2000_1_134 :
    Nat :=
  ec41470_2000_1_123 ec41470_2000_1_29

@[reducible] noncomputable def ec41470_2000_1_135 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 150788055424584724729164)) ec41470_2000_1_132

@[reducible] noncomputable def ec41470_2000_1_136 :
    Nat :=
  ec41470_2000_1_122 ec41470_2000_1_42

@[reducible] noncomputable def ec41470_2000_1_137 :
    Nat :=
  ec41470_2000_1_123 ec41470_2000_1_42

@[reducible] noncomputable def ec41470_2000_1_138 :
    Nat :=
  ec41470_2000_1_123 ec41470_2000_1_52

@[reducible] noncomputable def ec41470_2000_1_139 :
    Nat :=
  Nat.mul (nat_lit 100) ec41470_2000_1_137

@[reducible] noncomputable def ec41470_2000_1_140 :
    Nat :=
  Nat.mul (nat_lit 594) ec41470_2000_1_136

@[reducible] noncomputable def ec41470_2000_1_141 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec41470_2000_1_25 ec41470_2000_1_126

@[reducible] noncomputable def ec41470_2000_1_144 :
    Nat :=
  ec41470_2000_1_122 ec41470_2000_1_52

@[reducible] noncomputable def ec41470_2000_1_146 :
    Nat :=
  ec41470_2000_1_122 ec41470_2000_1_59

@[reducible] noncomputable def ec41470_2000_1_147 :
    Nat :=
  ec41470_2000_1_123 ec41470_2000_1_59

@[reducible] noncomputable def ec41470_2000_1_148 :
    Nat :=
  ec41470_2000_1_123 ec41470_2000_1_65

@[reducible] noncomputable def ec41470_2000_1_149 :
    Nat :=
  ec41470_2000_1_122 ec41470_2000_1_65

@[reducible] noncomputable def ec41470_2000_1_150 :
    Nat :=
  ec41470_2000_1_123 ec41470_2000_1_67

@[reducible] noncomputable def ec41470_2000_1_151 :
    Nat :=
  ec41470_2000_1_122 ec41470_2000_1_67

@[reducible] noncomputable def ec41470_2000_1_152 :
    Nat :=
  ec41470_2000_1_122 ec41470_2000_1_69

@[reducible] noncomputable def ec41470_2000_1_153 :
    Nat :=
  ec41470_2000_1_123 ec41470_2000_1_69

@[reducible] noncomputable def ec41470_2000_1_154 :
    Nat :=
  ec41470_2000_1_122 ec41470_2000_1_73

@[reducible] noncomputable def ec41470_2000_1_155 :
    Nat :=
  ec41470_2000_1_123 ec41470_2000_1_73

@[reducible] noncomputable def ec41470_2000_1_156 :
    Nat :=
  Nat.mul (nat_lit 10) ec41470_2000_1_154

@[reducible] noncomputable def ec41470_2000_1_157 :
    Nat :=
  Nat.mul (nat_lit 1) ec41470_2000_1_154

@[reducible] noncomputable def ec41470_2000_1_158 :
    Nat :=
  ec41470_2000_1_122 ec41470_2000_1_76

@[reducible] noncomputable def ec41470_2000_1_159 :
    Nat :=
  ec41470_2000_1_123 ec41470_2000_1_76

@[reducible] noncomputable def ec41470_2000_1_160 :
    Nat :=
  ec41470_2000_1_123 ec41470_2000_1_82

@[reducible] noncomputable def ec41470_2000_1_161 :
    Nat :=
  ec41470_2000_1_122 ec41470_2000_1_82

@[reducible] noncomputable def ec41470_2000_1_162 :
    Nat :=
  ec41470_2000_1_123 ec41470_2000_1_91

@[reducible] noncomputable def ec41470_2000_1_163 :
    Nat :=
  Nat.mul (nat_lit 256) ec41470_2000_1_160

@[reducible] noncomputable def ec41470_2000_1_164 :
    Nat :=
  ec41470_2000_1_122 ec41470_2000_1_91

@[reducible] noncomputable def ec41470_2000_1_165 :
    Nat :=
  Nat.mul (nat_lit 10) ec41470_2000_1_161

@[reducible] noncomputable def ec41470_2000_1_166 :
    Nat :=
  ec41470_2000_1_123 ec41470_2000_1_95

@[reducible] noncomputable def ec41470_2000_1_167 :
    Nat :=
  ec41470_2000_1_122 ec41470_2000_1_95

@[reducible] noncomputable def ec41470_2000_1_168 :
    Nat :=
  Nat.mul (nat_lit 1000) ec41470_2000_1_164

@[reducible] noncomputable def ec41470_2000_1_169 :
    Nat :=
  ec41470_2000_1_123 ec41470_2000_1_97

@[reducible] noncomputable def ec41470_2000_1_170 :
    Nat :=
  ec41470_2000_1_122 ec41470_2000_1_97

@[reducible] noncomputable def ec41470_2000_1_171 :
    Nat :=
  ec41470_2000_1_123 ec41470_2000_1_100

@[reducible] noncomputable def ec41470_2000_1_172 :
    Nat :=
  ec41470_2000_1_122 ec41470_2000_1_100

@[reducible] noncomputable def ec41470_2000_1_173 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2114139587521598222256452) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2114139587521598222256452) ec41470_2000_1_42) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2114139587521598222256452) ec41470_2000_1_42 ec41470_2000_1_77 (ec41470_2000_1_127 p)

@[reducible] noncomputable def ec41470_2000_1_174 :
    Nat :=
  Nat.mul (nat_lit 300) ec41470_2000_1_172

@[reducible] noncomputable def ec41470_2000_1_175 :
    Nat :=
  ec41470_2000_1_122 ec41470_2000_1_101

@[reducible] noncomputable def ec41470_2000_1_176 :
    Nat :=
  ec41470_2000_1_123 ec41470_2000_1_101

@[reducible] noncomputable def ec41470_2000_1_177 :
    Nat :=
  Nat.mul (nat_lit 4) ec41470_2000_1_171

@[reducible] noncomputable def ec41470_2000_1_178 :
    Nat :=
  ec41470_2000_1_123 ec41470_2000_1_103

@[reducible] noncomputable def ec41470_2000_1_179 :
    Nat :=
  ec41470_2000_1_122 ec41470_2000_1_103

@[reducible] noncomputable def ec41470_2000_1_180 :
    Nat :=
  ec41470_2000_1_123 ec41470_2000_1_105

@[reducible] noncomputable def ec41470_2000_1_181 :
    Nat :=
  ec41470_2000_1_122 ec41470_2000_1_105

@[reducible] noncomputable def ec41470_2000_1_182 :
    Nat :=
  ec41470_2000_1_122 ec41470_2000_1_108

@[reducible] noncomputable def ec41470_2000_1_183 :
    Nat :=
  ec41470_2000_1_123 ec41470_2000_1_108

@[reducible] noncomputable def ec41470_2000_1_184 :
    Nat :=
  ec41470_2000_1_123 ec41470_2000_1_111

@[reducible] noncomputable def ec41470_2000_1_185 :
    Nat :=
  ec41470_2000_1_122 ec41470_2000_1_111

@[reducible] noncomputable def ec41470_2000_1_186 :
    Nat :=
  ec41470_2000_1_122 ec41470_2000_1_112

@[reducible] noncomputable def ec41470_2000_1_187 :
    Nat :=
  Nat.mul (nat_lit 65536) ec41470_2000_1_185

@[reducible] noncomputable def ec41470_2000_1_188 :
    Nat :=
  ec41470_2000_1_123 ec41470_2000_1_112

@[reducible] noncomputable def ec41470_2000_1_189 :
    Nat :=
  ec41470_2000_1_122 ec41470_2000_1_115

@[reducible] noncomputable def ec41470_2000_1_190 :
    Nat :=
  ec41470_2000_1_123 ec41470_2000_1_115

@[reducible] noncomputable def ec41470_2000_1_191 :
    Nat :=
  Nat.mul (nat_lit 65536) ec41470_2000_1_186

@[reducible] noncomputable def ec41470_2000_1_192 :
    Nat :=
  ec41470_2000_1_122 ec41470_2000_1_120

@[reducible] noncomputable def ec41470_2000_1_193 :
    Nat :=
  Nat.mul (nat_lit 10000) ec41470_2000_1_189

@[reducible] noncomputable def ec41470_2000_1_194 :
    Nat :=
  ec41470_2000_1_123 ec41470_2000_1_120

@[reducible] noncomputable def ec41470_2000_1_195 :
    Nat :=
  Nat.add ec41470_2000_1_130 ec41470_2000_1_139

@[reducible] noncomputable def ec41470_2000_1_196 :
    Nat :=
  Nat.add ec41470_2000_1_144 ec41470_2000_1_128

@[reducible] noncomputable def ec41470_2000_1_197 :
    Nat :=
  Nat.add ec41470_2000_1_138 ec41470_2000_1_131

@[reducible] noncomputable def ec41470_2000_1_198 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2114139587521598222256452) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2114139587521598222256452) ec41470_2000_1_52) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2114139587521598222256452) ec41470_2000_1_52 (ec41470_2000_1_80 p) (ec41470_2000_1_173 p)

@[reducible] noncomputable def ec41470_2000_1_200 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 2190433320956657663336)) ec41470_2000_1_195

@[reducible] noncomputable def ec41470_2000_1_201 :
    Nat :=
  ec41470_2000_1_9 ec41470_2000_1_196

@[reducible] noncomputable def ec41470_2000_1_202 :
    Nat :=
  Nat.add ec41470_2000_1_150 ec41470_2000_1_131

@[reducible] noncomputable def ec41470_2000_1_203 :
    Nat :=
  Nat.add ec41470_2000_1_136 ec41470_2000_1_155

@[reducible] noncomputable def ec41470_2000_1_204 :
    Nat :=
  Nat.add ec41470_2000_1_151 ec41470_2000_1_148

@[reducible] noncomputable def ec41470_2000_1_205 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 65970697666459336684031)) ec41470_2000_1_203

@[reducible] noncomputable def ec41470_2000_1_206 :
    Nat :=
  ec41470_2000_1_5 ec41470_2000_1_204

@[reducible] noncomputable def ec41470_2000_1_208 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2114139587521598222256452) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2114139587521598222256452) ec41470_2000_1_59) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2114139587521598222256452) ec41470_2000_1_59 ec41470_2000_1_12 (ec41470_2000_1_198 p)

@[reducible] noncomputable def ec41470_2000_1_209 :
    Nat :=
  Nat.add ec41470_2000_1_167 ec41470_2000_1_133

@[reducible] noncomputable def ec41470_2000_1_210 :
    Nat :=
  Nat.add ec41470_2000_1_140 ec41470_2000_1_163

@[reducible] noncomputable def ec41470_2000_1_211 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 257698037759606783921)) ec41470_2000_1_210

@[reducible] noncomputable def ec41470_2000_1_212 :
    Nat :=
  Nat.add ec41470_2000_1_156 ec41470_2000_1_152

@[reducible] noncomputable def ec41470_2000_1_213 :
    Nat :=
  Nat.add ec41470_2000_1_149 ec41470_2000_1_162

@[reducible] noncomputable def ec41470_2000_1_214 :
    Nat :=
  Nat.add ec41470_2000_1_146 ec41470_2000_1_169

@[reducible] noncomputable def ec41470_2000_1_215 :
    Nat :=
  ec41470_2000_1_5 ec41470_2000_1_213

@[reducible] noncomputable def ec41470_2000_1_216 :
    Nat :=
  Nat.add ec41470_2000_1_165 ec41470_2000_1_153

@[reducible] noncomputable def ec41470_2000_1_217 :
    Nat :=
  ec41470_2000_1_7 ec41470_2000_1_214

@[reducible] noncomputable def ec41470_2000_1_218 :
    Nat :=
  Nat.add ec41470_2000_1_157 ec41470_2000_1_161

@[reducible] noncomputable def ec41470_2000_1_219 :
    Nat :=
  ec41470_2000_1_7 ec41470_2000_1_216

@[reducible] noncomputable def ec41470_2000_1_220 :
    Nat :=
  Nat.add ec41470_2000_1_129 ec41470_2000_1_190

@[reducible] noncomputable def ec41470_2000_1_221 :
    Nat :=
  Nat.add ec41470_2000_1_168 ec41470_2000_1_159

@[reducible] noncomputable def ec41470_2000_1_222 :
    Nat :=
  Nat.add ec41470_2000_1_158 ec41470_2000_1_166

@[reducible] noncomputable def ec41470_2000_1_223 :
    Nat :=
  ec41470_2000_1_9 ec41470_2000_1_220

@[reducible] noncomputable def ec41470_2000_1_224 :
    Nat :=
  ec41470_2000_1_4 ec41470_2000_1_221

@[reducible] noncomputable def ec41470_2000_1_225 :
    Nat :=
  ec41470_2000_1_4 ec41470_2000_1_222

@[reducible] noncomputable def ec41470_2000_1_226 :
    Nat :=
  Nat.add ec41470_2000_1_170 ec41470_2000_1_171

@[reducible] noncomputable def ec41470_2000_1_227 :
    Nat :=
  ec41470_2000_1_7 ec41470_2000_1_226

@[reducible] noncomputable def ec41470_2000_1_229 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2114139587521598222256452) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2114139587521598222256452) ec41470_2000_1_65) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2114139587521598222256452) ec41470_2000_1_65 (ec41470_2000_1_93 p) (ec41470_2000_1_208 p)

@[reducible] noncomputable def ec41470_2000_1_230 :
    Nat :=
  Nat.add ec41470_2000_1_182 ec41470_2000_1_177

@[reducible] noncomputable def ec41470_2000_1_231 :
    Nat :=
  Nat.add ec41470_2000_1_135 ec41470_2000_1_200

@[reducible] noncomputable def ec41470_2000_1_232 :
    Nat :=
  Nat.add ec41470_2000_1_179 ec41470_2000_1_181

@[reducible] noncomputable def ec41470_2000_1_233 :
    Nat :=
  Nat.add ec41470_2000_1_174 ec41470_2000_1_184

@[reducible] noncomputable def ec41470_2000_1_234 :
    Nat :=
  ec41470_2000_1_4 ec41470_2000_1_230

@[reducible] noncomputable def ec41470_2000_1_235 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 21990232555486445567)) ec41470_2000_1_233

@[reducible] noncomputable def ec41470_2000_1_236 :
    Nat :=
  Nat.add ec41470_2000_1_175 ec41470_2000_1_194

@[reducible] noncomputable def ec41470_2000_1_237 :
    Nat :=
  Nat.add ec41470_2000_1_190 ec41470_2000_1_180

@[reducible] noncomputable def ec41470_2000_1_238 :
    Nat :=
  ec41470_2000_1_4 ec41470_2000_1_236

@[reducible] noncomputable def ec41470_2000_1_239 :
    Nat :=
  ec41470_2000_1_4 ec41470_2000_1_237

@[reducible] noncomputable def ec41470_2000_1_240 :
    Nat :=
  Nat.add ec41470_2000_1_192 ec41470_2000_1_183

@[reducible] noncomputable def ec41470_2000_1_241 :
    Nat :=
  ec41470_2000_1_4 ec41470_2000_1_240

@[reducible] noncomputable def ec41470_2000_1_242 :
    Nat :=
  Nat.add ec41470_2000_1_193 ec41470_2000_1_188

@[reducible] noncomputable def ec41470_2000_1_243 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 33554431999)) ec41470_2000_1_242

@[reducible] noncomputable def ec41470_2000_1_244 :
    Nat :=
  Nat.add ec41470_2000_1_218 ec41470_2000_1_134

@[reducible] noncomputable def ec41470_2000_1_245 :
    Nat :=
  Nat.add ec41470_2000_1_212 ec41470_2000_1_147

@[reducible] noncomputable def ec41470_2000_1_246 :
    Nat :=
  ec41470_2000_1_7 ec41470_2000_1_245

@[reducible] noncomputable def ec41470_2000_1_247 :
    Nat :=
  ec41470_2000_1_4 ec41470_2000_1_244

@[reducible] noncomputable def ec41470_2000_1_248 :
    Nat :=
  Nat.add ec41470_2000_1_187 ec41470_2000_1_197

@[reducible] noncomputable def ec41470_2000_1_249 :
    Nat :=
  ec41470_2000_1_9 ec41470_2000_1_248

@[reducible] noncomputable def ec41470_2000_1_250 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2114139587521598222256452) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2114139587521598222256452) ec41470_2000_1_67) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2114139587521598222256452) ec41470_2000_1_67 (ec41470_2000_1_78 p) (ec41470_2000_1_229 p)

@[reducible] noncomputable def ec41470_2000_1_251 :
    Nat :=
  Nat.add ec41470_2000_1_191 ec41470_2000_1_202

@[reducible] noncomputable def ec41470_2000_1_252 :
    Nat :=
  ec41470_2000_1_5 ec41470_2000_1_251

@[reducible] noncomputable def ec41470_2000_1_253 :
    Nat :=
  Nat.add ec41470_2000_1_209 ec41470_2000_1_178

@[reducible] noncomputable def ec41470_2000_1_254 :
    Nat :=
  ec41470_2000_1_4 ec41470_2000_1_253

@[reducible] noncomputable def ec41470_2000_1_255 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2114139587521598222256452) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2114139587521598222256452) ec41470_2000_1_69) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2114139587521598222256452) ec41470_2000_1_69 ec41470_2000_1_16 (ec41470_2000_1_250 p)

@[reducible] noncomputable def ec41470_2000_1_256 :
    Nat :=
  Nat.add ec41470_2000_1_201 ec41470_2000_1_206

@[reducible] noncomputable def ec41470_2000_1_257 :
    Nat :=
  Nat.add ec41470_2000_1_232 ec41470_2000_1_176

@[reducible] noncomputable def ec41470_2000_1_258 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2114139587521598222256452) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2114139587521598222256452) ec41470_2000_1_73) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2114139587521598222256452) ec41470_2000_1_73 ec41470_2000_1_19 (ec41470_2000_1_255 p)

@[reducible] noncomputable def ec41470_2000_1_259 :
    Nat :=
  ec41470_2000_1_4 ec41470_2000_1_257

@[reducible] noncomputable def ec41470_2000_1_260 :
    Nat :=
  Nat.add ec41470_2000_1_211 ec41470_2000_1_217

@[reducible] noncomputable def ec41470_2000_1_261 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2114139587521598222256452) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2114139587521598222256452) ec41470_2000_1_76) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2114139587521598222256452) ec41470_2000_1_76 (ec41470_2000_1_75 p) (ec41470_2000_1_258 p)

@[reducible] noncomputable def ec41470_2000_1_262 :
    Nat :=
  Nat.add ec41470_2000_1_219 ec41470_2000_1_227

@[reducible] noncomputable def ec41470_2000_1_263 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2114139587521598222256452) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2114139587521598222256452) ec41470_2000_1_82) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2114139587521598222256452) ec41470_2000_1_82 ec41470_2000_1_13 (ec41470_2000_1_261 p)

@[reducible] noncomputable def ec41470_2000_1_264 :
    Nat :=
  Nat.add ec41470_2000_1_215 ec41470_2000_1_249

@[reducible] noncomputable def ec41470_2000_1_265 :
    Nat :=
  Nat.add ec41470_2000_1_234 ec41470_2000_1_235

@[reducible] noncomputable def ec41470_2000_1_266 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2114139587521598222256452) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2114139587521598222256452) ec41470_2000_1_91) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2114139587521598222256452) ec41470_2000_1_91 (ec41470_2000_1_14 p) (ec41470_2000_1_263 p)

@[reducible] noncomputable def ec41470_2000_1_267 :
    Nat :=
  Nat.add ec41470_2000_1_241 ec41470_2000_1_231

@[reducible] noncomputable def ec41470_2000_1_268 :
    Nat :=
  Nat.add ec41470_2000_1_239 ec41470_2000_1_247

@[reducible] noncomputable def ec41470_2000_1_269 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2114139587521598222256452) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2114139587521598222256452) ec41470_2000_1_95) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2114139587521598222256452) ec41470_2000_1_95 (ec41470_2000_1_18 p) (ec41470_2000_1_266 p)

@[reducible] noncomputable def ec41470_2000_1_270 :
    Nat :=
  Nat.add ec41470_2000_1_225 ec41470_2000_1_256

@[reducible] noncomputable def ec41470_2000_1_271 :
    Nat :=
  Nat.add ec41470_2000_1_254 ec41470_2000_1_238

@[reducible] noncomputable def ec41470_2000_1_272 :
    Nat :=
  Nat.add ec41470_2000_1_205 ec41470_2000_1_260

@[reducible] noncomputable def ec41470_2000_1_273 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2114139587521598222256452) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2114139587521598222256452) ec41470_2000_1_97) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2114139587521598222256452) ec41470_2000_1_97 ec41470_2000_1_106 (ec41470_2000_1_269 p)

@[reducible] noncomputable def ec41470_2000_1_274 :
    Nat :=
  Nat.add ec41470_2000_1_252 ec41470_2000_1_259

@[reducible] noncomputable def ec41470_2000_1_275 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2114139587521598222256452) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2114139587521598222256452) ec41470_2000_1_100) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2114139587521598222256452) ec41470_2000_1_100 (ec41470_2000_1_41 p) (ec41470_2000_1_273 p)

@[reducible] noncomputable def ec41470_2000_1_276 :
    Nat :=
  Nat.add ec41470_2000_1_223 ec41470_2000_1_264

@[reducible] noncomputable def ec41470_2000_1_277 :
    Nat :=
  Nat.add ec41470_2000_1_224 ec41470_2000_1_265

@[reducible] noncomputable def ec41470_2000_1_278 :
    Nat :=
  Nat.add ec41470_2000_1_246 ec41470_2000_1_262

@[reducible] noncomputable def ec41470_2000_1_279 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2114139587521598222256452) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2114139587521598222256452) ec41470_2000_1_101) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2114139587521598222256452) ec41470_2000_1_101 (ec41470_2000_1_114 p) (ec41470_2000_1_275 p)

@[reducible] noncomputable def ec41470_2000_1_280 :
    Nat :=
  Nat.add ec41470_2000_1_243 ec41470_2000_1_268

@[reducible] noncomputable def ec41470_2000_1_281 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2114139587521598222256452) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2114139587521598222256452) ec41470_2000_1_103) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2114139587521598222256452) ec41470_2000_1_103 (ec41470_2000_1_99 p) (ec41470_2000_1_279 p)

@[reducible] noncomputable def ec41470_2000_1_282 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2114139587521598222256452) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2114139587521598222256452) ec41470_2000_1_105) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2114139587521598222256452) ec41470_2000_1_105 (ec41470_2000_1_56 p) (ec41470_2000_1_281 p)

@[reducible] noncomputable def ec41470_2000_1_283 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2114139587521598222256452) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2114139587521598222256452) ec41470_2000_1_108) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2114139587521598222256452) ec41470_2000_1_108 (ec41470_2000_1_90 p) (ec41470_2000_1_282 p)

@[reducible] noncomputable def ec41470_2000_1_284 :
    Nat :=
  Nat.add ec41470_2000_1_267 ec41470_2000_1_270

@[reducible] noncomputable def ec41470_2000_1_285 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2114139587521598222256452) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2114139587521598222256452) ec41470_2000_1_111) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2114139587521598222256452) ec41470_2000_1_111 (ec41470_2000_1_88 p) (ec41470_2000_1_283 p)

@[reducible] noncomputable def ec41470_2000_1_286 :
    Nat :=
  Nat.add ec41470_2000_1_274 ec41470_2000_1_271

@[reducible] noncomputable def ec41470_2000_1_287 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2114139587521598222256452) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2114139587521598222256452) ec41470_2000_1_112) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2114139587521598222256452) ec41470_2000_1_112 (ec41470_2000_1_89 p) (ec41470_2000_1_285 p)

@[reducible] noncomputable def ec41470_2000_1_288 :
    Nat :=
  Nat.add ec41470_2000_1_272 ec41470_2000_1_278

@[reducible] noncomputable def ec41470_2000_1_289 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2114139587521598222256452) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2114139587521598222256452) ec41470_2000_1_115) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2114139587521598222256452) ec41470_2000_1_115 (ec41470_2000_1_47 p) (ec41470_2000_1_287 p)

@[reducible] noncomputable def ec41470_2000_1_290 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → OAI.NumberTheory.ABC.Effective.Fold.Plan p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2114139587521598222256452) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2114139587521598222256452) ec41470_2000_1_120) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2114139587521598222256452) ec41470_2000_1_120 (ec41470_2000_1_31 p r) (ec41470_2000_1_289 p)

@[reducible] noncomputable def ec41470_2000_1_292 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → OAI.NumberTheory.ABC.Effective.Fold.Plan p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2114139587521598222256452) ec41470_2000_1_121 (ec41470_2000_1_290 p r)

@[reducible] noncomputable def ec41470_2000_1_305 :
    Nat :=
  Nat.add ec41470_2000_1_277 ec41470_2000_1_280

@[reducible] noncomputable def ec41470_2000_1_307 :
    Nat :=
  Nat.add ec41470_2000_1_276 ec41470_2000_1_286

@[reducible] noncomputable def ec41470_2000_1_309 :
    Nat :=
  Nat.add ec41470_2000_1_284 ec41470_2000_1_305

@[reducible] noncomputable def ec41470_2000_1_310 :
    Nat :=
  Nat.add ec41470_2000_1_288 ec41470_2000_1_307

@[reducible] noncomputable def ec41470_2000_1_533 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → OAI.NumberTheory.ABC.Effective.Fold.Plan p → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_2000_1_1 p r

@[reducible] noncomputable def ec41470_2444_1_0 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) (nat_lit 1)

@[reducible] noncomputable def ec41470_2444_1_1 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8921468) (nat_lit 1)

@[reducible] noncomputable def ec41470_2444_1_2 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → OAI.NumberTheory.ABC.Effective.Fold.Plan p → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ @OAI.NumberTheory.ABC.Effective.Fold.Plan.hub p r

@[reducible] noncomputable def ec41470_2444_1_9 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) ec41470_2444_1_0

@[reducible] noncomputable def ec41470_2444_1_12 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8921468) ec41470_2444_1_1

@[reducible] noncomputable def ec41470_2444_1_13 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → OAI.NumberTheory.ABC.Effective.Fold.Plan p → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_2444_1_2 p r)

@[reducible] noncomputable def ec41470_2444_1_15 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)

@[reducible] noncomputable def ec41470_2444_1_16 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_2444_1_9

@[reducible] noncomputable def ec41470_2444_1_19 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_2444_1_9

@[reducible] noncomputable def ec41470_2444_1_20 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8921468) ec41470_2444_1_12

@[reducible] noncomputable def ec41470_2444_1_22 :
    Nat :=
  ec41470_2444_1_19 (nat_lit 1)

@[reducible] noncomputable def ec41470_2444_1_23 :
    Nat :=
  ec41470_2444_1_16 (nat_lit 1)

@[reducible] noncomputable def ec41470_2444_1_24 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_2444_1_15 p)

@[reducible] noncomputable def ec41470_2444_1_25 :
    Nat :=
  ec41470_2444_1_19 ec41470_2444_1_0

@[reducible] noncomputable def ec41470_2444_1_26 :
    Nat :=
  Nat.add (nat_lit 0) ec41470_2444_1_22

@[reducible] noncomputable def ec41470_2444_1_27 :
    Nat :=
  Nat.mul (nat_lit 10000000000) ec41470_2444_1_23

@[reducible] noncomputable def ec41470_2444_1_28 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8921468) ec41470_2444_1_20

@[reducible] noncomputable def ec41470_2444_1_29 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8921468) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8921468) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8921468) (nat_lit 1) ec41470_2444_1_18 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8921468))

@[reducible] noncomputable def ec41470_2444_1_30 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8921468) ec41470_2444_1_28

@[reducible] noncomputable def ec41470_2444_1_31 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) (nat_lit 1) ec41470_2444_1_18 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004))

@[reducible] noncomputable def ec41470_2444_1_32 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 9999999999)) ec41470_2444_1_26

@[reducible] noncomputable def ec41470_2444_1_34 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8921468) ec41470_2444_1_30

@[reducible] noncomputable def ec41470_2444_1_35 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8921468) ec41470_2444_1_34

@[reducible] noncomputable def ec41470_2444_1_38 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8921468) ec41470_2444_1_35

@[reducible] noncomputable def ec41470_2444_1_39 :
    OAI.NumberTheory.ABC.Effective.Params → Nat → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_2444_1_33 (ec41470_2444_1_15 p)

@[reducible] noncomputable def ec41470_2444_1_40 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8921468) ec41470_2444_1_38

@[reducible] noncomputable def ec41470_2444_1_41 :
    Real :=
  @OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))

@[reducible] noncomputable def ec41470_2444_1_42 :
    Nat :=
  Nat.add ec41470_2444_1_27 ec41470_2444_1_25

@[reducible] noncomputable def ec41470_2444_1_44 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8921468) ec41470_2444_1_40

@[reducible] noncomputable def ec41470_2444_1_45 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec41470_2444_1_41

@[reducible] noncomputable def ec41470_2444_1_46 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_2444_1_39 p ec41470_2444_1_11

@[reducible] noncomputable def ec41470_2444_1_47 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_2444_1_39 p ec41470_2444_1_14

@[reducible] noncomputable def ec41470_2444_1_48 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8921468) ec41470_2444_1_44

@[reducible] noncomputable def ec41470_2444_1_49 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_2444_1_46 p)

@[reducible] noncomputable def ec41470_2444_1_50 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_2444_1_47 p)

@[reducible] noncomputable def ec41470_2444_1_51 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8921468) ec41470_2444_1_48

@[reducible] noncomputable def ec41470_2444_1_52 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_2444_1_51

@[reducible] noncomputable def ec41470_2444_1_53 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_2444_1_51

@[reducible] noncomputable def ec41470_2444_1_54 :
    Nat :=
  ec41470_2444_1_53 (nat_lit 1)

@[reducible] noncomputable def ec41470_2444_1_55 :
    Nat :=
  ec41470_2444_1_52 (nat_lit 1)

@[reducible] noncomputable def ec41470_2444_1_56 :
    Nat :=
  ec41470_2444_1_53 ec41470_2444_1_1

@[reducible] noncomputable def ec41470_2444_1_57 :
    Nat :=
  Nat.add (nat_lit 0) ec41470_2444_1_54

@[reducible] noncomputable def ec41470_2444_1_58 :
    Nat :=
  ec41470_2444_1_52 ec41470_2444_1_1

@[reducible] noncomputable def ec41470_2444_1_60 :
    Nat :=
  Nat.mul (nat_lit 69) ec41470_2444_1_55

@[reducible] noncomputable def ec41470_2444_1_61 :
    Nat :=
  ec41470_2444_1_52 ec41470_2444_1_12

@[reducible] noncomputable def ec41470_2444_1_62 :
    Nat :=
  ec41470_2444_1_53 ec41470_2444_1_12

@[reducible] noncomputable def ec41470_2444_1_63 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 437666)) ec41470_2444_1_57

@[reducible] noncomputable def ec41470_2444_1_64 :
    Nat :=
  ec41470_2444_1_52 ec41470_2444_1_20

@[reducible] noncomputable def ec41470_2444_1_65 :
    Nat :=
  ec41470_2444_1_53 ec41470_2444_1_20

@[reducible] noncomputable def ec41470_2444_1_66 :
    Nat :=
  Nat.mul (nat_lit 214) ec41470_2444_1_65

@[reducible] noncomputable def ec41470_2444_1_67 :
    Nat :=
  ec41470_2444_1_53 ec41470_2444_1_28

@[reducible] noncomputable def ec41470_2444_1_68 :
    Nat :=
  ec41470_2444_1_52 ec41470_2444_1_28

@[reducible] noncomputable def ec41470_2444_1_69 :
    Nat :=
  Nat.mul (nat_lit 220) ec41470_2444_1_64

@[reducible] noncomputable def ec41470_2444_1_71 :
    Nat :=
  Nat.mul (nat_lit 594) ec41470_2444_1_68

@[reducible] noncomputable def ec41470_2444_1_72 :
    Nat :=
  Nat.mul (nat_lit 100) ec41470_2444_1_67

@[reducible] noncomputable def ec41470_2444_1_73 :
    Nat :=
  ec41470_2444_1_53 ec41470_2444_1_30

@[reducible] noncomputable def ec41470_2444_1_74 :
    Nat :=
  ec41470_2444_1_52 ec41470_2444_1_30

@[reducible] noncomputable def ec41470_2444_1_76 :
    Nat :=
  ec41470_2444_1_53 ec41470_2444_1_34

@[reducible] noncomputable def ec41470_2444_1_77 :
    Nat :=
  ec41470_2444_1_52 ec41470_2444_1_34

@[reducible] noncomputable def ec41470_2444_1_78 :
    Nat :=
  ec41470_2444_1_52 ec41470_2444_1_35

@[reducible] noncomputable def ec41470_2444_1_79 :
    Nat :=
  ec41470_2444_1_53 ec41470_2444_1_35

@[reducible] noncomputable def ec41470_2444_1_80 :
    Nat :=
  ec41470_2444_1_53 ec41470_2444_1_38

@[reducible] noncomputable def ec41470_2444_1_81 :
    Nat :=
  Nat.mul (nat_lit 10) ec41470_2444_1_78

@[reducible] noncomputable def ec41470_2444_1_82 :
    Nat :=
  ec41470_2444_1_52 ec41470_2444_1_38

@[reducible] noncomputable def ec41470_2444_1_83 :
    Nat :=
  ec41470_2444_1_53 ec41470_2444_1_40

@[reducible] noncomputable def ec41470_2444_1_84 :
    Nat :=
  Nat.mul (nat_lit 256) ec41470_2444_1_80

@[reducible] noncomputable def ec41470_2444_1_85 :
    Nat :=
  Nat.mul (nat_lit 10) ec41470_2444_1_82

@[reducible] noncomputable def ec41470_2444_1_86 :
    Nat :=
  ec41470_2444_1_52 ec41470_2444_1_40

@[reducible] noncomputable def ec41470_2444_1_87 :
    Nat :=
  ec41470_2444_1_52 ec41470_2444_1_44

@[reducible] noncomputable def ec41470_2444_1_88 :
    Nat :=
  ec41470_2444_1_53 ec41470_2444_1_44

@[reducible] noncomputable def ec41470_2444_1_89 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec41470_2444_1_41 (ec41470_2444_1_46 p)

@[reducible] noncomputable def ec41470_2444_1_90 :
    Nat :=
  ec41470_2444_1_52 ec41470_2444_1_48

@[reducible] noncomputable def ec41470_2444_1_91 :
    Nat :=
  ec41470_2444_1_53 ec41470_2444_1_48

@[reducible] noncomputable def ec41470_2444_1_92 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_2444_1_89 p)

@[reducible] noncomputable def ec41470_2444_1_93 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) ec41470_2444_1_0) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) ec41470_2444_1_0 ec41470_2444_1_70 ec41470_2444_1_31

@[reducible] noncomputable def ec41470_2444_1_94 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8921468) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8921468) ec41470_2444_1_1) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8921468) ec41470_2444_1_1 ec41470_2444_1_75 ec41470_2444_1_29

@[reducible] noncomputable def ec41470_2444_1_98 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec41470_2444_1_9 ec41470_2444_1_93

@[reducible] noncomputable def ec41470_2444_1_99 :
    Nat :=
  Nat.add ec41470_2444_1_58 ec41470_2444_1_65

@[reducible] noncomputable def ec41470_2444_1_100 :
    Nat :=
  ec41470_2444_1_4 ec41470_2444_1_99

@[reducible] noncomputable def ec41470_2444_1_101 :
    Nat :=
  Nat.add ec41470_2444_1_61 ec41470_2444_1_66

@[reducible] noncomputable def ec41470_2444_1_102 :
    Nat :=
  Nat.add ec41470_2444_1_74 ec41470_2444_1_56

@[reducible] noncomputable def ec41470_2444_1_103 :
    Nat :=
  Nat.add ec41470_2444_1_60 ec41470_2444_1_72

@[reducible] noncomputable def ec41470_2444_1_104 :
    Nat :=
  ec41470_2444_1_3 ec41470_2444_1_101

@[reducible] noncomputable def ec41470_2444_1_105 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 6342)) ec41470_2444_1_103

@[reducible] noncomputable def ec41470_2444_1_106 :
    Nat :=
  ec41470_2444_1_4 ec41470_2444_1_102

@[reducible] noncomputable def ec41470_2444_1_107 :
    Nat :=
  Nat.add ec41470_2444_1_62 ec41470_2444_1_79

@[reducible] noncomputable def ec41470_2444_1_108 :
    Nat :=
  Nat.add ec41470_2444_1_68 ec41470_2444_1_79

@[reducible] noncomputable def ec41470_2444_1_109 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 188799)) ec41470_2444_1_108

@[reducible] noncomputable def ec41470_2444_1_110 :
    Nat :=
  Nat.add ec41470_2444_1_69 ec41470_2444_1_83

@[reducible] noncomputable def ec41470_2444_1_111 :
    Nat :=
  Nat.add ec41470_2444_1_71 ec41470_2444_1_84

@[reducible] noncomputable def ec41470_2444_1_112 :
    Nat :=
  Nat.add ec41470_2444_1_81 ec41470_2444_1_77

@[reducible] noncomputable def ec41470_2444_1_113 :
    Nat :=
  ec41470_2444_1_3 ec41470_2444_1_110

@[reducible] noncomputable def ec41470_2444_1_114 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8921468) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8921468) ec41470_2444_1_12) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8921468) ec41470_2444_1_12 (ec41470_2444_1_49 p) ec41470_2444_1_94

@[reducible] noncomputable def ec41470_2444_1_115 :
    Nat :=
  Nat.add ec41470_2444_1_85 ec41470_2444_1_76

@[reducible] noncomputable def ec41470_2444_1_116 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 749)) ec41470_2444_1_111

@[reducible] noncomputable def ec41470_2444_1_117 :
    Nat :=
  ec41470_2444_1_4 ec41470_2444_1_115

@[reducible] noncomputable def ec41470_2444_1_118 :
    Nat :=
  Nat.add ec41470_2444_1_86 ec41470_2444_1_88

@[reducible] noncomputable def ec41470_2444_1_119 :
    Nat :=
  ec41470_2444_1_3 ec41470_2444_1_118

@[reducible] noncomputable def ec41470_2444_1_120 :
    Nat :=
  Nat.add ec41470_2444_1_87 ec41470_2444_1_91

@[reducible] noncomputable def ec41470_2444_1_121 :
    Nat :=
  ec41470_2444_1_3 ec41470_2444_1_120

@[reducible] noncomputable def ec41470_2444_1_122 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8921468) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8921468) ec41470_2444_1_20) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8921468) ec41470_2444_1_20 (ec41470_2444_1_24 p) (ec41470_2444_1_114 p)

@[reducible] noncomputable def ec41470_2444_1_123 :
    Nat :=
  Nat.add ec41470_2444_1_63 ec41470_2444_1_105

@[reducible] noncomputable def ec41470_2444_1_124 :
    Nat :=
  Nat.add ec41470_2444_1_112 ec41470_2444_1_73

@[reducible] noncomputable def ec41470_2444_1_125 :
    Nat :=
  Nat.add ec41470_2444_1_90 ec41470_2444_1_107

@[reducible] noncomputable def ec41470_2444_1_126 :
    Nat :=
  ec41470_2444_1_4 ec41470_2444_1_124

@[reducible] noncomputable def ec41470_2444_1_127 :
    Nat :=
  ec41470_2444_1_3 ec41470_2444_1_125

@[reducible] noncomputable def ec41470_2444_1_128 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8921468) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8921468) ec41470_2444_1_28) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8921468) ec41470_2444_1_28 ec41470_2444_1_45 (ec41470_2444_1_122 p)

@[reducible] noncomputable def ec41470_2444_1_129 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8921468) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8921468) ec41470_2444_1_30) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8921468) ec41470_2444_1_30 ec41470_2444_1_7 (ec41470_2444_1_128 p)

@[reducible] noncomputable def ec41470_2444_1_130 :
    Nat :=
  Nat.add ec41470_2444_1_117 ec41470_2444_1_100

@[reducible] noncomputable def ec41470_2444_1_131 :
    Nat :=
  Nat.add ec41470_2444_1_113 ec41470_2444_1_109

@[reducible] noncomputable def ec41470_2444_1_133 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8921468) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8921468) ec41470_2444_1_34) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8921468) ec41470_2444_1_34 ec41470_2444_1_5 (ec41470_2444_1_129 p)

@[reducible] noncomputable def ec41470_2444_1_134 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8921468) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8921468) ec41470_2444_1_35) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8921468) ec41470_2444_1_35 ec41470_2444_1_6 (ec41470_2444_1_133 p)

@[reducible] noncomputable def ec41470_2444_1_135 :
    Nat :=
  Nat.add ec41470_2444_1_106 ec41470_2444_1_126

@[reducible] noncomputable def ec41470_2444_1_136 :
    Nat :=
  Nat.add ec41470_2444_1_121 ec41470_2444_1_119

@[reducible] noncomputable def ec41470_2444_1_137 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8921468) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8921468) ec41470_2444_1_38) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8921468) ec41470_2444_1_38 ec41470_2444_1_8 (ec41470_2444_1_134 p)

@[reducible] noncomputable def ec41470_2444_1_138 :
    Nat :=
  Nat.add ec41470_2444_1_127 ec41470_2444_1_123

@[reducible] noncomputable def ec41470_2444_1_139 :
    Nat :=
  Nat.add ec41470_2444_1_104 ec41470_2444_1_131

@[reducible] noncomputable def ec41470_2444_1_140 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8921468) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8921468) ec41470_2444_1_40) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8921468) ec41470_2444_1_40 (ec41470_2444_1_50 p) (ec41470_2444_1_137 p)

@[reducible] noncomputable def ec41470_2444_1_141 :
    Nat :=
  Nat.add ec41470_2444_1_116 ec41470_2444_1_135

@[reducible] noncomputable def ec41470_2444_1_142 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → OAI.NumberTheory.ABC.Effective.Fold.Plan p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8921468) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8921468) ec41470_2444_1_44) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8921468) ec41470_2444_1_44 (ec41470_2444_1_13 p r) (ec41470_2444_1_140 p)

@[reducible] noncomputable def ec41470_2444_1_143 :
    Nat :=
  Nat.add ec41470_2444_1_130 ec41470_2444_1_136

@[reducible] noncomputable def ec41470_2444_1_144 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → OAI.NumberTheory.ABC.Effective.Fold.Plan p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8921468) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8921468) ec41470_2444_1_48) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8921468) ec41470_2444_1_48 (ec41470_2444_1_92 p) (ec41470_2444_1_142 p r)

@[reducible] noncomputable def ec41470_2444_1_148 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → OAI.NumberTheory.ABC.Effective.Fold.Plan p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8921468) ec41470_2444_1_51 (ec41470_2444_1_144 p r)

@[reducible] noncomputable def ec41470_2444_1_158 :
    Nat :=
  Nat.add ec41470_2444_1_138 ec41470_2444_1_139

@[reducible] noncomputable def ec41470_2444_1_159 :
    Nat :=
  Nat.add ec41470_2444_1_141 ec41470_2444_1_143

@[reducible] noncomputable def ec41470_2444_1_213 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → OAI.NumberTheory.ABC.Effective.Fold.Plan p → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_2444_1_2 p r

@[reducible] noncomputable def ec41470_2444_1_218 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → OAI.NumberTheory.ABC.Effective.Fold.Plan p → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_2444_1_13 p r

@[reducible] noncomputable def ec41470_3400_1_1 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.ABC.Scale.S (OAI.NumberTheory.ABC.Effective.Params.σ p)

@[reducible] noncomputable def ec41470_3400_1_2 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25440120) (nat_lit 1)

@[reducible] noncomputable def ec41470_3400_1_3 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36) (nat_lit 1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 36) (nat_lit 1)

@[reducible] noncomputable def ec41470_3400_1_5 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) (nat_lit 1)

@[reducible] noncomputable def ec41470_3400_1_6 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → OAI.NumberTheory.ABC.Effective.Fold.Plan p → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ @OAI.NumberTheory.ABC.Effective.Fold.Plan.far p r

@[reducible] noncomputable def ec41470_3400_1_11 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) (nat_lit 1)

@[reducible] noncomputable def ec41470_3400_1_12 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) (nat_lit 1)

@[reducible] noncomputable def ec41470_3400_1_13 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36) (nat_lit 1)

@[reducible] noncomputable def ec41470_3400_1_16 :
    OAI.NumberTheory.ABC.Effective.Params → Nat :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.ABC.Scale.n (OAI.NumberTheory.ABC.Effective.Params.σ p)

@[reducible] noncomputable def ec41470_3400_1_17 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 90886812) (nat_lit 1)

@[reducible] noncomputable def ec41470_3400_1_22 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) (nat_lit 1)

@[reducible] noncomputable def ec41470_3400_1_24 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 976598022415821463316910285784542982988800) (nat_lit 1)

@[reducible] noncomputable def ec41470_3400_1_28 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 90939804) (nat_lit 1)

@[reducible] noncomputable def ec41470_3400_1_29 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 90874012) (nat_lit 1)

@[reducible] noncomputable def ec41470_3400_1_31 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → OAI.NumberTheory.ABC.Effective.Fold.Plan p → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ @OAI.NumberTheory.ABC.Effective.Fold.Plan.pad p r

@[reducible] noncomputable def ec41470_3400_1_33 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5240600) (nat_lit 1)

@[reducible] noncomputable def ec41470_3400_1_36 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7346224) (nat_lit 1)

@[reducible] noncomputable def ec41470_3400_1_38 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1953196044831649394388800184242807518080000) (nat_lit 1)

@[reducible] noncomputable def ec41470_3400_1_41 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) (nat_lit 1)

@[reducible] noncomputable def ec41470_3400_1_42 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) (nat_lit 1)

@[reducible] noncomputable def ec41470_3400_1_43 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4) (nat_lit 1)

@[reducible] noncomputable def ec41470_3400_1_44 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) (nat_lit 1)

@[reducible] noncomputable def ec41470_3400_1_46 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19403257560140390905493542400) (nat_lit 1)

@[reducible] noncomputable def ec41470_3400_1_47 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1382920) (nat_lit 1)

@[reducible] noncomputable def ec41470_3400_1_48 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → OAI.NumberTheory.ABC.Effective.Fold.Plan p → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ @OAI.NumberTheory.ABC.Effective.Fold.Plan.hub p r

@[reducible] noncomputable def ec41470_3400_1_49 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) (nat_lit 1)

@[reducible] noncomputable def ec41470_3400_1_50 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17763960) (nat_lit 1)

@[reducible] noncomputable def ec41470_3400_1_56 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.ABC.Effective.Params.X p)

@[reducible] noncomputable def ec41470_3400_1_71 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.ABC.Effective.Params.H p)

@[reducible] noncomputable def ec41470_3400_1_72 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → OAI.NumberTheory.ABC.Effective.Fold.Plan p → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ Real.exp (ec41470_3400_1_48 p r)

@[reducible] noncomputable def ec41470_3400_1_79 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) ec41470_3400_1_42

@[reducible] noncomputable def ec41470_3400_1_80 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) ec41470_3400_1_11 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) ec41470_3400_1_11) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) ec41470_3400_1_11

@[reducible] noncomputable def ec41470_3400_1_81 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → OAI.NumberTheory.ABC.Effective.Fold.Plan p → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1_6 p r)

@[reducible] noncomputable def ec41470_3400_1_82 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1_21 (OAI.NumberTheory.ABC.Effective.Params.T p)

@[reducible] noncomputable def ec41470_3400_1_85 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 90874012) ec41470_3400_1_29

@[reducible] noncomputable def ec41470_3400_1_86 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25440120) ec41470_3400_1_2

@[reducible] noncomputable def ec41470_3400_1_87 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1_21 (OAI.NumberTheory.ABC.Effective.Params.k p)

@[reducible] noncomputable def ec41470_3400_1_88 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5240600) ec41470_3400_1_33

@[reducible] noncomputable def ec41470_3400_1_89 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36) ec41470_3400_1_13

@[reducible] noncomputable def ec41470_3400_1_90 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1953196044831649394388800184242807518080000) ec41470_3400_1_38

@[reducible] noncomputable def ec41470_3400_1_92 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3400_1_43 (nat_lit 1)

@[reducible] noncomputable def ec41470_3400_1_93 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) ec41470_3400_1_41

@[reducible] noncomputable def ec41470_3400_1_95 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) ec41470_3400_1_44

@[reducible] noncomputable def ec41470_3400_1_96 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 90886812) ec41470_3400_1_17

@[reducible] noncomputable def ec41470_3400_1_97 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) ec41470_3400_1_11

@[reducible] noncomputable def ec41470_3400_1_100 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36) ec41470_3400_1_13 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36) ec41470_3400_1_13) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 36) ec41470_3400_1_13

@[reducible] noncomputable def ec41470_3400_1_101 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1_43 (nat_lit 1)

@[reducible] noncomputable def ec41470_3400_1_102 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1_21 (OAI.NumberTheory.ABC.Effective.Params.q p)

@[reducible] noncomputable def ec41470_3400_1_104 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → OAI.NumberTheory.ABC.Effective.Fold.Plan p → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1_31 p r)

@[reducible] noncomputable def ec41470_3400_1_105 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19403257560140390905493542400) ec41470_3400_1_46

@[reducible] noncomputable def ec41470_3400_1_106 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17763960) ec41470_3400_1_50

@[reducible] noncomputable def ec41470_3400_1_108 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_24

@[reducible] noncomputable def ec41470_3400_1_109 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1382920) ec41470_3400_1_47

@[reducible] noncomputable def ec41470_3400_1_110 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) ec41470_3400_1_5

@[reducible] noncomputable def ec41470_3400_1_111 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1_21 (OAI.NumberTheory.ABC.Effective.Params.s p)

@[reducible] noncomputable def ec41470_3400_1_112 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1_1 p)

@[reducible] noncomputable def ec41470_3400_1_114 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 90939804) ec41470_3400_1_28

@[reducible] noncomputable def ec41470_3400_1_115 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → OAI.NumberTheory.ABC.Effective.Fold.Plan p → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1_48 p r)

@[reducible] noncomputable def ec41470_3400_1_116 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) ec41470_3400_1_22

@[reducible] noncomputable def ec41470_3400_1_117 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) ec41470_3400_1_49

@[reducible] noncomputable def ec41470_3400_1_120 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) ec41470_3400_1_12

@[reducible] noncomputable def ec41470_3400_1_121 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7346224) ec41470_3400_1_36

@[reducible] noncomputable def ec41470_3400_1_126 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1_79

@[reducible] noncomputable def ec41470_3400_1_127 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1_89

@[reducible] noncomputable def ec41470_3400_1_132 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3400_1_110

@[reducible] noncomputable def ec41470_3400_1_133 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3400_1_79

@[reducible] noncomputable def ec41470_3400_1_136 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3400_1_89

@[reducible] noncomputable def ec41470_3400_1_137 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1_110

@[reducible] noncomputable def ec41470_3400_1_139 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3400_1_117

@[reducible] noncomputable def ec41470_3400_1_144 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1_20 (ec41470_3400_1_1 p)

@[reducible] noncomputable def ec41470_3400_1_147 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1_117

@[reducible] noncomputable def ec41470_3400_1_148 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → OAI.NumberTheory.ABC.Effective.Fold.Plan p → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1_72 p r)

@[reducible] noncomputable def ec41470_3400_1_150 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_3400_1_112 p)

@[reducible] noncomputable def ec41470_3400_1_151 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → OAI.NumberTheory.ABC.Effective.Fold.Plan p → Real → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_3400_1_115 p r)

@[reducible] noncomputable def ec41470_3400_1_152 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000) (ec41470_3400_1_56 p)

@[reducible] noncomputable def ec41470_3400_1_153 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1_95

@[reducible] noncomputable def ec41470_3400_1_154 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3400_1_95

@[reducible] noncomputable def ec41470_3400_1_155 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) (ec41470_3400_1_56 p)

@[reducible] noncomputable def ec41470_3400_1_156 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1_21 (ec41470_3400_1_16 p)

@[reducible] noncomputable def ec41470_3400_1_157 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 90886812) ec41470_3400_1_96

@[reducible] noncomputable def ec41470_3400_1_158 :
    Nat :=
  Nat.add (nat_lit 0) ec41470_3400_1_101

@[reducible] noncomputable def ec41470_3400_1_161 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) ec41470_3400_1_93

@[reducible] noncomputable def ec41470_3400_1_162 :
    Nat :=
  ec41470_3400_1_137 (nat_lit 1)

@[reducible] noncomputable def ec41470_3400_1_163 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7346224) ec41470_3400_1_121

@[reducible] noncomputable def ec41470_3400_1_164 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 90874012) ec41470_3400_1_85

@[reducible] noncomputable def ec41470_3400_1_165 :
    Nat :=
  ec41470_3400_1_127 (nat_lit 1)

@[reducible] noncomputable def ec41470_3400_1_166 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25440120) ec41470_3400_1_86

@[reducible] noncomputable def ec41470_3400_1_167 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_108

@[reducible] noncomputable def ec41470_3400_1_168 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1953196044831649394388800184242807518080000) ec41470_3400_1_90

@[reducible] noncomputable def ec41470_3400_1_169 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) ec41470_3400_1_97 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) ec41470_3400_1_97) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) ec41470_3400_1_97

@[reducible] noncomputable def ec41470_3400_1_170 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36) ec41470_3400_1_89 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 36) ec41470_3400_1_89

@[reducible] noncomputable def ec41470_3400_1_171 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) ec41470_3400_1_97

@[reducible] noncomputable def ec41470_3400_1_173 :
    Nat :=
  ec41470_3400_1_153 (nat_lit 1)

@[reducible] noncomputable def ec41470_3400_1_175 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) ec41470_3400_1_116

@[reducible] noncomputable def ec41470_3400_1_177 :
    Nat :=
  ec41470_3400_1_136 (nat_lit 1)

@[reducible] noncomputable def ec41470_3400_1_178 :
    Nat :=
  Nat.add ec41470_3400_1_92 (nat_lit 0)

@[reducible] noncomputable def ec41470_3400_1_179 :
    Nat :=
  ec41470_3400_1_133 (nat_lit 1)

@[reducible] noncomputable def ec41470_3400_1_180 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1_111 p)

@[reducible] noncomputable def ec41470_3400_1_183 :
    Nat :=
  ec41470_3400_1_132 (nat_lit 1)

@[reducible] noncomputable def ec41470_3400_1_185 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17763960) ec41470_3400_1_106

@[reducible] noncomputable def ec41470_3400_1_186 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1_82 p)

@[reducible] noncomputable def ec41470_3400_1_187 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1_102 p)

@[reducible] noncomputable def ec41470_3400_1_188 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1_87 p)

@[reducible] noncomputable def ec41470_3400_1_190 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5240600) ec41470_3400_1_88

@[reducible] noncomputable def ec41470_3400_1_191 :
    Nat :=
  ec41470_3400_1_139 (nat_lit 1)

@[reducible] noncomputable def ec41470_3400_1_192 :
    Nat :=
  ec41470_3400_1_147 (nat_lit 1)

@[reducible] noncomputable def ec41470_3400_1_194 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) ec41470_3400_1_120

@[reducible] noncomputable def ec41470_3400_1_195 :
    Nat :=
  ec41470_3400_1_126 (nat_lit 1)

@[reducible] noncomputable def ec41470_3400_1_196 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1382920) ec41470_3400_1_109

@[reducible] noncomputable def ec41470_3400_1_197 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19403257560140390905493542400) ec41470_3400_1_105

@[reducible] noncomputable def ec41470_3400_1_199 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 90939804) ec41470_3400_1_114

@[reducible] noncomputable def ec41470_3400_1_201 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1_161

@[reducible] noncomputable def ec41470_3400_1_202 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1_190

@[reducible] noncomputable def ec41470_3400_1_204 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3400_1_196

@[reducible] noncomputable def ec41470_3400_1_205 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3400_1_161

@[reducible] noncomputable def ec41470_3400_1_206 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1_196

@[reducible] noncomputable def ec41470_3400_1_211 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1_144 p)

@[reducible] noncomputable def ec41470_3400_1_212 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1_156 p)

@[reducible] noncomputable def ec41470_3400_1_213 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3400_1_171

@[reducible] noncomputable def ec41470_3400_1_215 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3400_1_190

@[reducible] noncomputable def ec41470_3400_1_216 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1_175

@[reducible] noncomputable def ec41470_3400_1_218 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1_20 (ec41470_3400_1_87 p)

@[reducible] noncomputable def ec41470_3400_1_221 :
    OAI.NumberTheory.ABC.Effective.Params → Real → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_3400_1_187 p)

@[reducible] noncomputable def ec41470_3400_1_222 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 8) (ec41470_3400_1_156 p)

@[reducible] noncomputable def ec41470_3400_1_223 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1_163

@[reducible] noncomputable def ec41470_3400_1_224 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1_171

@[reducible] noncomputable def ec41470_3400_1_226 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3400_1_175

@[reducible] noncomputable def ec41470_3400_1_229 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3400_1_163

@[reducible] noncomputable def ec41470_3400_1_230 :
    Nat :=
  ec41470_3400_1_202 (nat_lit 1)

@[reducible] noncomputable def ec41470_3400_1_231 :
    Nat :=
  ec41470_3400_1_224 (nat_lit 1)

@[reducible] noncomputable def ec41470_3400_1_232 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) ec41470_3400_1_194

@[reducible] noncomputable def ec41470_3400_1_234 :
    Nat :=
  ec41470_3400_1_137 ec41470_3400_1_5

@[reducible] noncomputable def ec41470_3400_1_235 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 90886812) ec41470_3400_1_157

@[reducible] noncomputable def ec41470_3400_1_237 :
    Nat :=
  ec41470_3400_1_147 ec41470_3400_1_49

@[reducible] noncomputable def ec41470_3400_1_238 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1953196044831649394388800184242807518080000) ec41470_3400_1_168

@[reducible] noncomputable def ec41470_3400_1_239 :
    Nat :=
  Nat.mul (nat_lit 8) ec41470_3400_1_177

@[reducible] noncomputable def ec41470_3400_1_240 :
    Nat :=
  ec41470_3400_1_229 (nat_lit 1)

@[reducible] noncomputable def ec41470_3400_1_242 :
    Nat :=
  Nat.mul (nat_lit 70) ec41470_3400_1_192

@[reducible] noncomputable def ec41470_3400_1_243 :
    Nat :=
  ec41470_3400_1_126 ec41470_3400_1_42

@[reducible] noncomputable def ec41470_3400_1_244 :
    Nat :=
  Nat.add ec41470_3400_1_179 (nat_lit 0)

@[reducible] noncomputable def ec41470_3400_1_245 :
    Nat :=
  ec41470_3400_1_133 ec41470_3400_1_42

@[reducible] noncomputable def ec41470_3400_1_247 :
    Nat :=
  ec41470_3400_1_215 (nat_lit 1)

@[reducible] noncomputable def ec41470_3400_1_248 :
    Nat :=
  ec41470_3400_1_127 ec41470_3400_1_13

@[reducible] noncomputable def ec41470_3400_1_249 :
    Nat :=
  ec41470_3400_1_139 ec41470_3400_1_49

@[reducible] noncomputable def ec41470_3400_1_251 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1953196044831649394388800184242807518080000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1953196044831649394388800184242807518080000) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1953196044831649394388800184242807518080000) (nat_lit 1) ec41470_3400_1_60 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1953196044831649394388800184242807518080000))

@[reducible] noncomputable def ec41470_3400_1_252 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19403257560140390905493542400) ec41470_3400_1_197

@[reducible] noncomputable def ec41470_3400_1_253 :
    Nat :=
  ec41470_3400_1_204 (nat_lit 1)

@[reducible] noncomputable def ec41470_3400_1_254 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 90939804) ec41470_3400_1_199

@[reducible] noncomputable def ec41470_3400_1_255 :
    Nat :=
  Nat.add (nat_lit 0) ec41470_3400_1_162

@[reducible] noncomputable def ec41470_3400_1_257 :
    Nat :=
  ec41470_3400_1_205 (nat_lit 1)

@[reducible] noncomputable def ec41470_3400_1_258 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) (ec41470_3400_1_188 p)

@[reducible] noncomputable def ec41470_3400_1_259 :
    Nat :=
  ec41470_3400_1_213 (nat_lit 1)

@[reducible] noncomputable def ec41470_3400_1_260 :
    Nat :=
  Nat.add (nat_lit 0) ec41470_3400_1_165

@[reducible] noncomputable def ec41470_3400_1_261 :
    Nat :=
  ec41470_3400_1_153 ec41470_3400_1_44

@[reducible] noncomputable def ec41470_3400_1_262 :
    Nat :=
  ec41470_3400_1_216 (nat_lit 1)

@[reducible] noncomputable def ec41470_3400_1_263 :
    Nat :=
  ec41470_3400_1_223 (nat_lit 1)

@[reducible] noncomputable def ec41470_3400_1_265 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 19403257560140390905493542400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19403257560140390905493542400) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 19403257560140390905493542400) (nat_lit 1) ec41470_3400_1_60 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 19403257560140390905493542400))

@[reducible] noncomputable def ec41470_3400_1_266 :
    Nat :=
  ec41470_3400_1_136 ec41470_3400_1_13

@[reducible] noncomputable def ec41470_3400_1_267 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 976598022415821463316910285784542982988800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 976598022415821463316910285784542982988800) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 976598022415821463316910285784542982988800) (nat_lit 1) ec41470_3400_1_60 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 976598022415821463316910285784542982988800))

@[reducible] noncomputable def ec41470_3400_1_268 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_167

@[reducible] noncomputable def ec41470_3400_1_269 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (ec41470_3400_1_180 p)

@[reducible] noncomputable def ec41470_3400_1_270 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 214) (ec41470_3400_1_180 p)

@[reducible] noncomputable def ec41470_3400_1_271 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 300) (ec41470_3400_1_180 p)

@[reducible] noncomputable def ec41470_3400_1_272 :
    Nat :=
  ec41470_3400_1_154 ec41470_3400_1_44

@[reducible] noncomputable def ec41470_3400_1_273 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 90874012) ec41470_3400_1_164

@[reducible] noncomputable def ec41470_3400_1_274 :
    Nat :=
  ec41470_3400_1_201 (nat_lit 1)

@[reducible] noncomputable def ec41470_3400_1_275 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25440120) ec41470_3400_1_166

@[reducible] noncomputable def ec41470_3400_1_276 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17763960) ec41470_3400_1_185

@[reducible] noncomputable def ec41470_3400_1_277 :
    Nat :=
  ec41470_3400_1_226 (nat_lit 1)

@[reducible] noncomputable def ec41470_3400_1_278 :
    Nat :=
  Nat.mul (nat_lit 6) ec41470_3400_1_195

@[reducible] noncomputable def ec41470_3400_1_279 :
    Nat :=
  Nat.mul (nat_lit 10000000000) ec41470_3400_1_183

@[reducible] noncomputable def ec41470_3400_1_280 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) ec41470_3400_1_171 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec41470_3400_1_171

@[reducible] noncomputable def ec41470_3400_1_281 :
    Nat :=
  ec41470_3400_1_206 (nat_lit 1)

@[reducible] noncomputable def ec41470_3400_1_282 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (ec41470_3400_1_180 p)

@[reducible] noncomputable def ec41470_3400_1_283 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1_276

@[reducible] noncomputable def ec41470_3400_1_284 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1_218 p)

@[reducible] noncomputable def ec41470_3400_1_285 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1_275

@[reducible] noncomputable def ec41470_3400_1_287 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3400_1_232

@[reducible] noncomputable def ec41470_3400_1_289 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1_232

@[reducible] noncomputable def ec41470_3400_1_290 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3400_1_276

@[reducible] noncomputable def ec41470_3400_1_291 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3400_1_275

@[reducible] noncomputable def ec41470_3400_1_292 :
    Nat :=
  Nat.mul (nat_lit 20493) ec41470_3400_1_253

@[reducible] noncomputable def ec41470_3400_1_293 :
    Nat :=
  Nat.mul (nat_lit 5865) ec41470_3400_1_240

@[reducible] noncomputable def ec41470_3400_1_294 :
    Nat :=
  ec41470_3400_1_226 ec41470_3400_1_22

@[reducible] noncomputable def ec41470_3400_1_295 :
    Nat :=
  Nat.mul (nat_lit 10) ec41470_3400_1_272

@[reducible] noncomputable def ec41470_3400_1_296 :
    Nat :=
  ec41470_3400_1_224 ec41470_3400_1_11

@[reducible] noncomputable def ec41470_3400_1_297 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 90874012) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 90874012) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 90874012) (nat_lit 1) ec41470_3400_1_140 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 90874012))

@[reducible] noncomputable def ec41470_3400_1_298 :
    Nat :=
  ec41470_3400_1_287 (nat_lit 1)

@[reducible] noncomputable def ec41470_3400_1_299 :
    Nat :=
  Nat.mul (nat_lit 69) ec41470_3400_1_257

@[reducible] noncomputable def ec41470_3400_1_300 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_268

@[reducible] noncomputable def ec41470_3400_1_302 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 90939804) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 90939804) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 90939804) (nat_lit 1) ec41470_3400_1_140 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 90939804))

@[reducible] noncomputable def ec41470_3400_1_303 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7346224) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7346224) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7346224) (nat_lit 1) ec41470_3400_1_140 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 7346224))

@[reducible] noncomputable def ec41470_3400_1_304 :
    Nat :=
  Nat.mul (nat_lit 8) ec41470_3400_1_266

@[reducible] noncomputable def ec41470_3400_1_305 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 90939804) ec41470_3400_1_254

@[reducible] noncomputable def ec41470_3400_1_306 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) (nat_lit 1) ec41470_3400_1_140 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 25508))

@[reducible] noncomputable def ec41470_3400_1_307 :
    Nat :=
  ec41470_3400_1_216 ec41470_3400_1_22

@[reducible] noncomputable def ec41470_3400_1_308 :
    Nat :=
  Nat.mul (nat_lit 100) ec41470_3400_1_249

@[reducible] noncomputable def ec41470_3400_1_309 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) (nat_lit 1) ec41470_3400_1_140 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 503944))

@[reducible] noncomputable def ec41470_3400_1_310 :
    Nat :=
  ec41470_3400_1_223 ec41470_3400_1_36

@[reducible] noncomputable def ec41470_3400_1_311 :
    Nat :=
  ec41470_3400_1_289 (nat_lit 1)

@[reducible] noncomputable def ec41470_3400_1_312 :
    Nat :=
  Nat.mul (nat_lit 5865) ec41470_3400_1_259

@[reducible] noncomputable def ec41470_3400_1_313 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1382920) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1382920) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1382920) (nat_lit 1) ec41470_3400_1_140 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1382920))

@[reducible] noncomputable def ec41470_3400_1_314 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17763960) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17763960) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17763960) (nat_lit 1) ec41470_3400_1_140 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 17763960))

@[reducible] noncomputable def ec41470_3400_1_315 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 90874012) ec41470_3400_1_273

@[reducible] noncomputable def ec41470_3400_1_316 :
    Nat :=
  ec41470_3400_1_202 ec41470_3400_1_33

@[reducible] noncomputable def ec41470_3400_1_317 :
    Nat :=
  ec41470_3400_1_291 (nat_lit 1)

@[reducible] noncomputable def ec41470_3400_1_318 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17874000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17874000) (nat_lit 1) ec41470_3400_1_140 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 17874000))

@[reducible] noncomputable def ec41470_3400_1_319 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) (nat_lit 1) ec41470_3400_1_140 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004))

@[reducible] noncomputable def ec41470_3400_1_320 :
    Nat :=
  Nat.add (nat_lit 0) ec41470_3400_1_261

@[reducible] noncomputable def ec41470_3400_1_321 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25440120) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25440120) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25440120) (nat_lit 1) ec41470_3400_1_140 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 25440120))

@[reducible] noncomputable def ec41470_3400_1_322 :
    Nat :=
  ec41470_3400_1_213 ec41470_3400_1_11

@[reducible] noncomputable def ec41470_3400_1_323 :
    Nat :=
  Nat.mul (nat_lit 5865) ec41470_3400_1_231

@[reducible] noncomputable def ec41470_3400_1_324 :
    Nat :=
  ec41470_3400_1_206 ec41470_3400_1_47

@[reducible] noncomputable def ec41470_3400_1_325 :
    Nat :=
  Nat.add (nat_lit 0) ec41470_3400_1_243

@[reducible] noncomputable def ec41470_3400_1_326 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 90886812) ec41470_3400_1_235

@[reducible] noncomputable def ec41470_3400_1_327 :
    Nat :=
  ec41470_3400_1_229 ec41470_3400_1_36

@[reducible] noncomputable def ec41470_3400_1_328 :
    Nat :=
  ec41470_3400_1_201 ec41470_3400_1_41

@[reducible] noncomputable def ec41470_3400_1_329 :
    Nat :=
  ec41470_3400_1_285 (nat_lit 1)

@[reducible] noncomputable def ec41470_3400_1_330 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5240600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5240600) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5240600) (nat_lit 1) ec41470_3400_1_140 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5240600))

@[reducible] noncomputable def ec41470_3400_1_331 :
    Nat :=
  ec41470_3400_1_283 (nat_lit 1)

@[reducible] noncomputable def ec41470_3400_1_332 :
    Nat :=
  Nat.mul (nat_lit 69) ec41470_3400_1_277

@[reducible] noncomputable def ec41470_3400_1_333 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) (nat_lit 1) ec41470_3400_1_140 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680))

@[reducible] noncomputable def ec41470_3400_1_335 :
    Nat :=
  Nat.add (nat_lit 0) ec41470_3400_1_248

@[reducible] noncomputable def ec41470_3400_1_336 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36) (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1_3 (ec41470_3400_1_156 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 36))

@[reducible] noncomputable def ec41470_3400_1_337 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19403257560140390905493542400) ec41470_3400_1_252

@[reducible] noncomputable def ec41470_3400_1_339 :
    Nat :=
  Nat.mul (nat_lit 5865) ec41470_3400_1_247

@[reducible] noncomputable def ec41470_3400_1_340 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 90886812) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 90886812) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 90886812) (nat_lit 1) ec41470_3400_1_140 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 90886812))

@[reducible] noncomputable def ec41470_3400_1_341 :
    Nat :=
  ec41470_3400_1_204 ec41470_3400_1_47

@[reducible] noncomputable def ec41470_3400_1_342 :
    Nat :=
  ec41470_3400_1_205 ec41470_3400_1_41

@[reducible] noncomputable def ec41470_3400_1_343 :
    Nat :=
  ec41470_3400_1_290 (nat_lit 1)

@[reducible] noncomputable def ec41470_3400_1_344 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1953196044831649394388800184242807518080000) ec41470_3400_1_238

@[reducible] noncomputable def ec41470_3400_1_345 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) (nat_lit 1) ec41470_3400_1_140 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1076))

@[reducible] noncomputable def ec41470_3400_1_346 :
    Nat :=
  ec41470_3400_1_215 ec41470_3400_1_33

@[reducible] noncomputable def ec41470_3400_1_348 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 9999999999)) ec41470_3400_1_255

@[reducible] noncomputable def ec41470_3400_1_349 :
    Nat :=
  ec41470_3400_1_4 ec41470_3400_1_260

@[reducible] noncomputable def ec41470_3400_1_351 :
    OAI.NumberTheory.ABC.Effective.Params → Real → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1_174 (ec41470_3400_1_102 p)

@[reducible] noncomputable def ec41470_3400_1_353 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 5)) ec41470_3400_1_244

@[reducible] noncomputable def ec41470_3400_1_356 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_3400_1_186 p) (ec41470_3400_1_71 p)

@[reducible] noncomputable def ec41470_3400_1_361 :
    Nat :=
  Nat.mul (nat_lit 12800) ec41470_3400_1_324

@[reducible] noncomputable def ec41470_3400_1_362 :
    Nat :=
  ec41470_3400_1_202 ec41470_3400_1_88

@[reducible] noncomputable def ec41470_3400_1_363 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 90939804) ec41470_3400_1_305

@[reducible] noncomputable def ec41470_3400_1_364 :
    Nat :=
  Nat.mul (nat_lit 627555) ec41470_3400_1_317

@[reducible] noncomputable def ec41470_3400_1_365 :
    Nat :=
  ec41470_3400_1_204 ec41470_3400_1_109

@[reducible] noncomputable def ec41470_3400_1_366 :
    Nat :=
  ec41470_3400_1_205 ec41470_3400_1_93

@[reducible] noncomputable def ec41470_3400_1_367 :
    Nat :=
  ec41470_3400_1_285 ec41470_3400_1_2

@[reducible] noncomputable def ec41470_3400_1_368 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 90886812) ec41470_3400_1_326

@[reducible] noncomputable def ec41470_3400_1_369 :
    Nat :=
  ec41470_3400_1_201 ec41470_3400_1_93

@[reducible] noncomputable def ec41470_3400_1_370 :
    Nat :=
  ec41470_3400_1_206 ec41470_3400_1_109

@[reducible] noncomputable def ec41470_3400_1_371 :
    Nat :=
  Nat.mul (nat_lit 20493) ec41470_3400_1_298

@[reducible] noncomputable def ec41470_3400_1_372 :
    Nat :=
  Nat.mul (nat_lit 69) ec41470_3400_1_298

@[reducible] noncomputable def ec41470_3400_1_373 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1953196044831649394388800184242807518080000) ec41470_3400_1_344

@[reducible] noncomputable def ec41470_3400_1_374 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → OAI.NumberTheory.ABC.Effective.Fold.Plan p → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_221 p (ec41470_3400_1_104 p r)

@[reducible] noncomputable def ec41470_3400_1_375 :
    Nat :=
  Nat.add (nat_lit 0) ec41470_3400_1_331

@[reducible] noncomputable def ec41470_3400_1_376 :
    Nat :=
  Nat.add (nat_lit 0) ec41470_3400_1_329

@[reducible] noncomputable def ec41470_3400_1_377 :
    Nat :=
  Nat.mul (nat_lit 7) ec41470_3400_1_331

@[reducible] noncomputable def ec41470_3400_1_379 :
    Nat :=
  Nat.mul (nat_lit 256) ec41470_3400_1_307

@[reducible] noncomputable def ec41470_3400_1_380 :
    Nat :=
  ec41470_3400_1_229 ec41470_3400_1_121

@[reducible] noncomputable def ec41470_3400_1_381 :
    Nat :=
  Nat.mul (nat_lit 439875) ec41470_3400_1_343

@[reducible] noncomputable def ec41470_3400_1_382 :
    Nat :=
  ec41470_3400_1_289 ec41470_3400_1_12

@[reducible] noncomputable def ec41470_3400_1_383 :
    Nat :=
  ec41470_3400_1_226 ec41470_3400_1_116

@[reducible] noncomputable def ec41470_3400_1_384 :
    Nat :=
  ec41470_3400_1_216 ec41470_3400_1_116

@[reducible] noncomputable def ec41470_3400_1_385 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_3400_1_212 p) ec41470_3400_1_73

@[reducible] noncomputable def ec41470_3400_1_386 :
    Nat :=
  ec41470_3400_1_287 ec41470_3400_1_12

@[reducible] noncomputable def ec41470_3400_1_387 :
    Nat :=
  ec41470_3400_1_224 ec41470_3400_1_97

@[reducible] noncomputable def ec41470_3400_1_388 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19403257560140390905493542400) ec41470_3400_1_337

@[reducible] noncomputable def ec41470_3400_1_389 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 90874012) ec41470_3400_1_315

@[reducible] noncomputable def ec41470_3400_1_390 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_300

@[reducible] noncomputable def ec41470_3400_1_391 :
    Nat :=
  ec41470_3400_1_213 ec41470_3400_1_97

@[reducible] noncomputable def ec41470_3400_1_392 :
    Nat :=
  ec41470_3400_1_291 ec41470_3400_1_2

@[reducible] noncomputable def ec41470_3400_1_393 :
    Nat :=
  Nat.mul (nat_lit 256) ec41470_3400_1_322

@[reducible] noncomputable def ec41470_3400_1_394 :
    Nat :=
  Nat.mul (nat_lit 7) ec41470_3400_1_329

@[reducible] noncomputable def ec41470_3400_1_395 :
    Nat :=
  Nat.mul (nat_lit 10) ec41470_3400_1_341

@[reducible] noncomputable def ec41470_3400_1_396 :
    Nat :=
  ec41470_3400_1_215 ec41470_3400_1_88

@[reducible] noncomputable def ec41470_3400_1_397 :
    Nat :=
  ec41470_3400_1_283 ec41470_3400_1_50

@[reducible] noncomputable def ec41470_3400_1_398 :
    Nat :=
  ec41470_3400_1_223 ec41470_3400_1_121

@[reducible] noncomputable def ec41470_3400_1_402 :
    Nat :=
  ec41470_3400_1_4 ec41470_3400_1_335

@[reducible] noncomputable def ec41470_3400_1_403 :
    OAI.NumberTheory.ABC.Effective.Params → Nat → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1_355 (OAI.NumberTheory.ABC.Effective.Params.X p)

@[reducible] noncomputable def ec41470_3400_1_404 :
    Nat :=
  ec41470_3400_1_14 ec41470_3400_1_320

@[reducible] noncomputable def ec41470_3400_1_405 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1_174 (ec41470_3400_1_82 p) (OAI.NumberTheory.ABC.Effective.Params.H p)

@[reducible] noncomputable def ec41470_3400_1_406 :
    Nat :=
  Nat.mul (nat_lit 256) ec41470_3400_1_398

@[reducible] noncomputable def ec41470_3400_1_407 :
    Nat :=
  ec41470_3400_1_289 ec41470_3400_1_120

@[reducible] noncomputable def ec41470_3400_1_408 :
    Nat :=
  Nat.add ec41470_3400_1_392 (nat_lit 0)

@[reducible] noncomputable def ec41470_3400_1_409 :
    Nat :=
  Nat.mul (nat_lit 300) ec41470_3400_1_380

@[reducible] noncomputable def ec41470_3400_1_410 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → OAI.NumberTheory.ABC.Effective.Fold.Plan p → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_351 p (ec41470_3400_1_6 p r)

@[reducible] noncomputable def ec41470_3400_1_411 :
    Nat :=
  Nat.mul (nat_lit 214) ec41470_3400_1_396

@[reducible] noncomputable def ec41470_3400_1_412 :
    Nat :=
  Nat.mul (nat_lit 594) ec41470_3400_1_383

@[reducible] noncomputable def ec41470_3400_1_413 :
    Nat :=
  ec41470_3400_1_287 ec41470_3400_1_120

@[reducible] noncomputable def ec41470_3400_1_414 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 90886812) ec41470_3400_1_368

@[reducible] noncomputable def ec41470_3400_1_415 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19403257560140390905493542400) ec41470_3400_1_388

@[reducible] noncomputable def ec41470_3400_1_416 :
    Nat :=
  Nat.mul (nat_lit 100) ec41470_3400_1_384

@[reducible] noncomputable def ec41470_3400_1_417 :
    Nat :=
  ec41470_3400_1_285 ec41470_3400_1_86

@[reducible] noncomputable def ec41470_3400_1_418 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → OAI.NumberTheory.ABC.Effective.Fold.Plan p → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_351 p (ec41470_3400_1_31 p r)

@[reducible] noncomputable def ec41470_3400_1_419 :
    Nat :=
  ec41470_3400_1_283 ec41470_3400_1_106

@[reducible] noncomputable def ec41470_3400_1_420 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 90939804) ec41470_3400_1_363

@[reducible] noncomputable def ec41470_3400_1_421 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 90874012) ec41470_3400_1_389

@[reducible] noncomputable def ec41470_3400_1_422 :
    Nat :=
  Nat.mul (nat_lit 100) ec41470_3400_1_382

@[reducible] noncomputable def ec41470_3400_1_423 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1953196044831649394388800184242807518080000) ec41470_3400_1_373

@[reducible] noncomputable def ec41470_3400_1_425 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_390

@[reducible] noncomputable def ec41470_3400_1_426 :
    Nat :=
  Nat.mul (nat_lit 64) ec41470_3400_1_397

@[reducible] noncomputable def ec41470_3400_1_427 :
    Nat :=
  Nat.mul (nat_lit 10) ec41470_3400_1_386

@[reducible] noncomputable def ec41470_3400_1_428 :
    Nat :=
  Nat.mul (nat_lit 100) ec41470_3400_1_369

@[reducible] noncomputable def ec41470_3400_1_429 :
    Nat :=
  Nat.mul (nat_lit 256) ec41470_3400_1_387

@[reducible] noncomputable def ec41470_3400_1_430 :
    Nat :=
  Nat.mul (nat_lit 256) ec41470_3400_1_362

@[reducible] noncomputable def ec41470_3400_1_431 :
    Nat :=
  ec41470_3400_1_290 ec41470_3400_1_106

@[reducible] noncomputable def ec41470_3400_1_436 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 6218205)) ec41470_3400_1_376

@[reducible] noncomputable def ec41470_3400_1_437 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1_405 p)

@[reducible] noncomputable def ec41470_3400_1_438 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 4370077)) ec41470_3400_1_375

@[reducible] noncomputable def ec41470_3400_1_443 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 90886812) ec41470_3400_1_414

@[reducible] noncomputable def ec41470_3400_1_444 :
    Nat :=
  ec41470_3400_1_291 ec41470_3400_1_166

@[reducible] noncomputable def ec41470_3400_1_445 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → OAI.NumberTheory.ABC.Effective.Fold.Plan p → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1_418 p r)

@[reducible] noncomputable def ec41470_3400_1_446 :
    Nat :=
  ec41470_3400_1_290 ec41470_3400_1_185

@[reducible] noncomputable def ec41470_3400_1_447 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → OAI.NumberTheory.ABC.Effective.Fold.Plan p → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1_410 p r)

@[reducible] noncomputable def ec41470_3400_1_448 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19403257560140390905493542400) ec41470_3400_1_415

@[reducible] noncomputable def ec41470_3400_1_449 :
    Nat :=
  ec41470_3400_1_287 ec41470_3400_1_194

@[reducible] noncomputable def ec41470_3400_1_450 :
    Nat :=
  ec41470_3400_1_289 ec41470_3400_1_194

@[reducible] noncomputable def ec41470_3400_1_451 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 90874012) ec41470_3400_1_421

@[reducible] noncomputable def ec41470_3400_1_452 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1953196044831649394388800184242807518080000) ec41470_3400_1_423

@[reducible] noncomputable def ec41470_3400_1_453 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 90939804) ec41470_3400_1_420

@[reducible] noncomputable def ec41470_3400_1_454 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_425

@[reducible] noncomputable def ec41470_3400_1_455 :
    Nat :=
  Nat.mul (nat_lit 128) ec41470_3400_1_417

@[reducible] noncomputable def ec41470_3400_1_456 :
    Nat :=
  ec41470_3400_1_285 ec41470_3400_1_166

@[reducible] noncomputable def ec41470_3400_1_457 :
    OAI.NumberTheory.ABC.Effective.Params → Nat → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1_355 (ec41470_3400_1_111 p)

@[reducible] noncomputable def ec41470_3400_1_458 :
    OAI.NumberTheory.ABC.Effective.Params → Nat → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1_355 (ec41470_3400_1_87 p)

@[reducible] noncomputable def ec41470_3400_1_459 :
    Nat :=
  Nat.add ec41470_3400_1_431 (nat_lit 0)

@[reducible] noncomputable def ec41470_3400_1_460 :
    Nat :=
  ec41470_3400_1_283 ec41470_3400_1_185

@[reducible] noncomputable def ec41470_3400_1_461 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1_424 (ec41470_3400_1_1 p)

@[reducible] noncomputable def ec41470_3400_1_462 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 1279)) ec41470_3400_1_408

@[reducible] noncomputable def ec41470_3400_1_463 :
    Real :=
  @OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))

@[reducible] noncomputable def ec41470_3400_1_464 :
    Nat :=
  Nat.mul (nat_lit 10) ec41470_3400_1_444

@[reducible] noncomputable def ec41470_3400_1_465 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 90886812) ec41470_3400_1_443

@[reducible] noncomputable def ec41470_3400_1_466 :
    OAI.NumberTheory.ABC.Effective.Params → Nat :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.k p) ec41470_3400_1_113

@[reducible] noncomputable def ec41470_3400_1_467 :
    Nat :=
  Nat.add ec41470_3400_1_239 ec41470_3400_1_248

@[reducible] noncomputable def ec41470_3400_1_468 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1_378 (ec41470_3400_1_144 p)

@[reducible] noncomputable def ec41470_3400_1_469 :
    Nat :=
  Nat.add ec41470_3400_1_304 ec41470_3400_1_165

@[reducible] noncomputable def ec41470_3400_1_470 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1_403 p ec41470_3400_1_84

@[reducible] noncomputable def ec41470_3400_1_471 :
    Nat :=
  Nat.mul (nat_lit 1280) ec41470_3400_1_450

@[reducible] noncomputable def ec41470_3400_1_472 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1953196044831649394388800184242807518080000) ec41470_3400_1_452

@[reducible] noncomputable def ec41470_3400_1_473 :
    Nat :=
  Nat.add ec41470_3400_1_245 ec41470_3400_1_278

@[reducible] noncomputable def ec41470_3400_1_474 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19403257560140390905493542400) ec41470_3400_1_448

@[reducible] noncomputable def ec41470_3400_1_475 :
    Nat :=
  Nat.add ec41470_3400_1_295 ec41470_3400_1_173

@[reducible] noncomputable def ec41470_3400_1_476 :
    Nat :=
  Nat.mul (nat_lit 64) ec41470_3400_1_460

@[reducible] noncomputable def ec41470_3400_1_478 :
    Nat :=
  Nat.mul (nat_lit 64) ec41470_3400_1_456

@[reducible] noncomputable def ec41470_3400_1_479 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_454

@[reducible] noncomputable def ec41470_3400_1_480 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 90939804) ec41470_3400_1_453

@[reducible] noncomputable def ec41470_3400_1_481 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1_403 p ec41470_3400_1_91

@[reducible] noncomputable def ec41470_3400_1_482 :
    Nat :=
  Nat.mul (nat_lit 10) ec41470_3400_1_446

@[reducible] noncomputable def ec41470_3400_1_483 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 90874012) ec41470_3400_1_451

@[reducible] noncomputable def ec41470_3400_1_485 :
    Nat :=
  Nat.add ec41470_3400_1_279 ec41470_3400_1_234

@[reducible] noncomputable def ec41470_3400_1_487 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) ec41470_3400_1_41) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) ec41470_3400_1_41 ec41470_3400_1_58 ec41470_3400_1_345

@[reducible] noncomputable def ec41470_3400_1_488 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 19403257560140390905493542400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19403257560140390905493542400) ec41470_3400_1_46) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 19403257560140390905493542400) ec41470_3400_1_46 ec41470_3400_1_140 ec41470_3400_1_265

@[reducible] noncomputable def ec41470_3400_1_489 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 976598022415821463316910285784542982988800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_24) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_24 ec41470_3400_1_140 ec41470_3400_1_267

@[reducible] noncomputable def ec41470_3400_1_490 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 639)) ec41470_3400_1_459

@[reducible] noncomputable def ec41470_3400_1_491 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) ec41470_3400_1_22) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) ec41470_3400_1_22 ec41470_3400_1_67 ec41470_3400_1_309

@[reducible] noncomputable def ec41470_3400_1_492 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → OAI.NumberTheory.ABC.Effective.Fold.Plan p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1953196044831649394388800184242807518080000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1953196044831649394388800184242807518080000) ec41470_3400_1_38) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1953196044831649394388800184242807518080000) ec41470_3400_1_38 (ec41470_3400_1_148 p r) ec41470_3400_1_251

@[reducible] noncomputable def ec41470_3400_1_493 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17874000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) ec41470_3400_1_12) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17874000) ec41470_3400_1_12 ec41470_3400_1_58 ec41470_3400_1_318

@[reducible] noncomputable def ec41470_3400_1_494 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1382920) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1382920) ec41470_3400_1_47) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1382920) ec41470_3400_1_47 ec41470_3400_1_67 ec41470_3400_1_313

@[reducible] noncomputable def ec41470_3400_1_497 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 90874012) ec41470_3400_1_483

@[reducible] noncomputable def ec41470_3400_1_498 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1_470 p)

@[reducible] noncomputable def ec41470_3400_1_499 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_479

@[reducible] noncomputable def ec41470_3400_1_501 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 90939804) ec41470_3400_1_480

@[reducible] noncomputable def ec41470_3400_1_502 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19403257560140390905493542400) ec41470_3400_1_474

@[reducible] noncomputable def ec41470_3400_1_503 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec41470_3400_1_463

@[reducible] noncomputable def ec41470_3400_1_504 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1_481 p)

@[reducible] noncomputable def ec41470_3400_1_505 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 90886812) ec41470_3400_1_465

@[reducible] noncomputable def ec41470_3400_1_506 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1_468 p)

@[reducible] noncomputable def ec41470_3400_1_507 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1953196044831649394388800184242807518080000) ec41470_3400_1_472

@[reducible] noncomputable def ec41470_3400_1_508 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1_458 p ec41470_3400_1_83

@[reducible] noncomputable def ec41470_3400_1_509 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1_457 p ec41470_3400_1_94

@[reducible] noncomputable def ec41470_3400_1_510 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1_457 p ec41470_3400_1_118

@[reducible] noncomputable def ec41470_3400_1_511 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1_457 p ec41470_3400_1_77

@[reducible] noncomputable def ec41470_3400_1_513 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1_21 (ec41470_3400_1_466 p)

@[reducible] noncomputable def ec41470_3400_1_514 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1_458 p ec41470_3400_1_113

@[reducible] noncomputable def ec41470_3400_1_515 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 90874012) ec41470_3400_1_497

@[reducible] noncomputable def ec41470_3400_1_516 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 90886812) ec41470_3400_1_505

@[reducible] noncomputable def ec41470_3400_1_517 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1953196044831649394388800184242807518080000) ec41470_3400_1_507

@[reducible] noncomputable def ec41470_3400_1_518 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ Real.exp (ec41470_3400_1_510 p)

@[reducible] noncomputable def ec41470_3400_1_520 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19403257560140390905493542400) ec41470_3400_1_502

@[reducible] noncomputable def ec41470_3400_1_522 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ Real.exp (ec41470_3400_1_508 p)

@[reducible] noncomputable def ec41470_3400_1_523 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec41470_3400_1_503

@[reducible] noncomputable def ec41470_3400_1_524 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 8) ec41470_3400_1_503

@[reducible] noncomputable def ec41470_3400_1_526 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec41470_3400_1_503

@[reducible] noncomputable def ec41470_3400_1_527 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec41470_3400_1_503

@[reducible] noncomputable def ec41470_3400_1_528 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 406) ec41470_3400_1_503

@[reducible] noncomputable def ec41470_3400_1_529 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_499

@[reducible] noncomputable def ec41470_3400_1_530 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) ec41470_3400_1_11) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1_80 (ec41470_3400_1_180 p) ec41470_3400_1_306

@[reducible] noncomputable def ec41470_3400_1_531 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64) ec41470_3400_1_503

@[reducible] noncomputable def ec41470_3400_1_532 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 90939804) ec41470_3400_1_501

@[reducible] noncomputable def ec41470_3400_1_533 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec41470_3400_1_503

@[reducible] noncomputable def ec41470_3400_1_538 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1_510 p)

@[reducible] noncomputable def ec41470_3400_1_539 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1_515

@[reducible] noncomputable def ec41470_3400_1_540 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25440120) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25440120) ec41470_3400_1_2) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25440120) ec41470_3400_1_2 ec41470_3400_1_219 ec41470_3400_1_321

@[reducible] noncomputable def ec41470_3400_1_541 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → OAI.NumberTheory.ABC.Effective.Fold.Plan p → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_3400_1_445 p r) (ec41470_3400_1_148 p r)

@[reducible] noncomputable def ec41470_3400_1_542 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4) (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4) (nat_lit 1) (ec41470_3400_1_468 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4))

@[reducible] noncomputable def ec41470_3400_1_543 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1_511 p)

@[reducible] noncomputable def ec41470_3400_1_544 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1_514 p)

@[reducible] noncomputable def ec41470_3400_1_545 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3400_1_515

@[reducible] noncomputable def ec41470_3400_1_546 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1_509 p)

@[reducible] noncomputable def ec41470_3400_1_547 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1_508 p)

@[reducible] noncomputable def ec41470_3400_1_548 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1_513 p)

@[reducible] noncomputable def ec41470_3400_1_551 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19403257560140390905493542400) ec41470_3400_1_520

@[reducible] noncomputable def ec41470_3400_1_552 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_529

@[reducible] noncomputable def ec41470_3400_1_553 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1_20 (ec41470_3400_1_509 p)

@[reducible] noncomputable def ec41470_3400_1_554 :
    Nat :=
  Nat.add ec41470_3400_1_292 ec41470_3400_1_361

@[reducible] noncomputable def ec41470_3400_1_555 :
    Nat :=
  ec41470_3400_1_545 (nat_lit 1)

@[reducible] noncomputable def ec41470_3400_1_556 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1_522 p)

@[reducible] noncomputable def ec41470_3400_1_557 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1_518 p)

@[reducible] noncomputable def ec41470_3400_1_558 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1953196044831649394388800184242807518080000) ec41470_3400_1_517

@[reducible] noncomputable def ec41470_3400_1_559 :
    Nat :=
  Nat.add ec41470_3400_1_391 ec41470_3400_1_296

@[reducible] noncomputable def ec41470_3400_1_560 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 90886812) ec41470_3400_1_516

@[reducible] noncomputable def ec41470_3400_1_561 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_3400_1_546 p)

@[reducible] noncomputable def ec41470_3400_1_562 :
    Nat :=
  ec41470_3400_1_539 (nat_lit 1)

@[reducible] noncomputable def ec41470_3400_1_563 :
    Nat :=
  Nat.add ec41470_3400_1_366 ec41470_3400_1_328

@[reducible] noncomputable def ec41470_3400_1_564 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 90939804) ec41470_3400_1_532

@[reducible] noncomputable def ec41470_3400_1_565 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 128) (ec41470_3400_1_543 p)

@[reducible] noncomputable def ec41470_3400_1_566 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1_560

@[reducible] noncomputable def ec41470_3400_1_567 :
    Real → Real :=
  ec41470_3400_1_174 ec41470_3400_1_463

@[reducible] noncomputable def ec41470_3400_1_568 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec41470_3400_1_547 p)

@[reducible] noncomputable def ec41470_3400_1_569 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → OAI.NumberTheory.ABC.Effective.Fold.Plan p → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_174 (ec41470_3400_1_418 p r) (ec41470_3400_1_72 p r)

@[reducible] noncomputable def ec41470_3400_1_570 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3400_1_564

@[reducible] noncomputable def ec41470_3400_1_571 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64) (ec41470_3400_1_538 p)

@[reducible] noncomputable def ec41470_3400_1_572 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → OAI.NumberTheory.ABC.Effective.Fold.Plan p → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_174 (ec41470_3400_1_410 p r) (ec41470_3400_1_72 p r)

@[reducible] noncomputable def ec41470_3400_1_573 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1_564

@[reducible] noncomputable def ec41470_3400_1_574 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec41470_3400_1_543 p)

@[reducible] noncomputable def ec41470_3400_1_575 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_3400_1_498 p) ec41470_3400_1_58

@[reducible] noncomputable def ec41470_3400_1_577 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3400_1_560

@[reducible] noncomputable def ec41470_3400_1_578 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_552

@[reducible] noncomputable def ec41470_3400_1_579 :
    Nat :=
  Nat.add (nat_lit 0) ec41470_3400_1_562

@[reducible] noncomputable def ec41470_3400_1_580 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1_553 p)

@[reducible] noncomputable def ec41470_3400_1_581 :
    Nat :=
  Nat.add ec41470_3400_1_293 ec41470_3400_1_406

@[reducible] noncomputable def ec41470_3400_1_584 :
    Nat :=
  Nat.add ec41470_3400_1_409 ec41470_3400_1_310

@[reducible] noncomputable def ec41470_3400_1_585 :
    Nat :=
  ec41470_3400_1_545 ec41470_3400_1_29

@[reducible] noncomputable def ec41470_3400_1_586 :
    Nat :=
  ec41470_3400_1_570 (nat_lit 1)

@[reducible] noncomputable def ec41470_3400_1_587 :
    Nat :=
  Nat.add ec41470_3400_1_339 ec41470_3400_1_430

@[reducible] noncomputable def ec41470_3400_1_588 :
    Nat :=
  Nat.add ec41470_3400_1_312 ec41470_3400_1_429

@[reducible] noncomputable def ec41470_3400_1_589 :
    Nat :=
  ec41470_3400_1_566 (nat_lit 1)

@[reducible] noncomputable def ec41470_3400_1_590 :
    Nat :=
  Nat.mul (nat_lit 69) ec41470_3400_1_555

@[reducible] noncomputable def ec41470_3400_1_591 :
    Nat :=
  Nat.add ec41470_3400_1_332 ec41470_3400_1_416

@[reducible] noncomputable def ec41470_3400_1_592 :
    Nat :=
  Nat.add ec41470_3400_1_411 ec41470_3400_1_316

@[reducible] noncomputable def ec41470_3400_1_593 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19403257560140390905493542400) ec41470_3400_1_551

@[reducible] noncomputable def ec41470_3400_1_594 :
    Nat :=
  Nat.add ec41470_3400_1_299 ec41470_3400_1_428

@[reducible] noncomputable def ec41470_3400_1_595 :
    Nat :=
  Nat.add ec41470_3400_1_395 ec41470_3400_1_370

@[reducible] noncomputable def ec41470_3400_1_596 :
    Nat :=
  ec41470_3400_1_577 (nat_lit 1)

@[reducible] noncomputable def ec41470_3400_1_597 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1953196044831649394388800184242807518080000) ec41470_3400_1_558

@[reducible] noncomputable def ec41470_3400_1_598 :
    Nat :=
  ec41470_3400_1_539 ec41470_3400_1_29

@[reducible] noncomputable def ec41470_3400_1_599 :
    Nat :=
  ec41470_3400_1_573 (nat_lit 1)

@[reducible] noncomputable def ec41470_3400_1_600 :
    Nat :=
  ec41470_3400_1_26 ec41470_3400_1_559

@[reducible] noncomputable def ec41470_3400_1_601 :
    Nat :=
  ec41470_3400_1_14 ec41470_3400_1_554

@[reducible] noncomputable def ec41470_3400_1_602 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → OAI.NumberTheory.ABC.Effective.Fold.Plan p → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1_569 p r)

@[reducible] noncomputable def ec41470_3400_1_603 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1_174 ec41470_3400_1_486 (OAI.NumberTheory.ABC.Effective.Params.H p)

@[reducible] noncomputable def ec41470_3400_1_604 :
    Nat :=
  ec41470_3400_1_8 ec41470_3400_1_563

@[reducible] noncomputable def ec41470_3400_1_606 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → OAI.NumberTheory.ABC.Effective.Fold.Plan p → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1_572 p r)

@[reducible] noncomputable def ec41470_3400_1_607 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_3400_1_543 p) ec41470_3400_1_58

@[reducible] noncomputable def ec41470_3400_1_608 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19403257560140390905493542400) ec41470_3400_1_593

@[reducible] noncomputable def ec41470_3400_1_609 :
    OAI.NumberTheory.ABC.Effective.Params → Real → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1_174 (ec41470_3400_1_514 p)

@[reducible] noncomputable def ec41470_3400_1_610 :
    Nat :=
  Nat.add ec41470_3400_1_412 ec41470_3400_1_379

@[reducible] noncomputable def ec41470_3400_1_611 :
    Nat :=
  ec41470_3400_1_545 ec41470_3400_1_85

@[reducible] noncomputable def ec41470_3400_1_612 :
    Nat :=
  ec41470_3400_1_577 ec41470_3400_1_17

@[reducible] noncomputable def ec41470_3400_1_613 :
    Nat :=
  Nat.add ec41470_3400_1_381 ec41470_3400_1_426

@[reducible] noncomputable def ec41470_3400_1_614 :
    Nat :=
  ec41470_3400_1_570 ec41470_3400_1_28

@[reducible] noncomputable def ec41470_3400_1_615 :
    Nat :=
  Nat.add ec41470_3400_1_372 ec41470_3400_1_422

@[reducible] noncomputable def ec41470_3400_1_616 :
    Nat :=
  Nat.add (nat_lit 0) ec41470_3400_1_599

@[reducible] noncomputable def ec41470_3400_1_617 :
    Nat :=
  ec41470_3400_1_566 ec41470_3400_1_17

@[reducible] noncomputable def ec41470_3400_1_618 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_578

@[reducible] noncomputable def ec41470_3400_1_619 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1953196044831649394388800184242807518080000) ec41470_3400_1_597

@[reducible] noncomputable def ec41470_3400_1_620 :
    Nat :=
  ec41470_3400_1_539 ec41470_3400_1_85

@[reducible] noncomputable def ec41470_3400_1_621 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4) ec41470_3400_1_43 (ec41470_3400_1_542 p)

@[reducible] noncomputable def ec41470_3400_1_622 :
    Nat :=
  Nat.mul (nat_lit 69) ec41470_3400_1_596

@[reducible] noncomputable def ec41470_3400_1_623 :
    Nat :=
  ec41470_3400_1_573 ec41470_3400_1_28

@[reducible] noncomputable def ec41470_3400_1_626 :
    Nat :=
  Nat.add (nat_lit 0) ec41470_3400_1_589

@[reducible] noncomputable def ec41470_3400_1_627 :
    Nat :=
  Nat.mul (nat_lit 69) ec41470_3400_1_586

@[reducible] noncomputable def ec41470_3400_1_629 :
    Nat :=
  ec41470_3400_1_26 ec41470_3400_1_592

@[reducible] noncomputable def ec41470_3400_1_631 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 213)) ec41470_3400_1_587

@[reducible] noncomputable def ec41470_3400_1_632 :
    Nat :=
  ec41470_3400_1_26 ec41470_3400_1_584

@[reducible] noncomputable def ec41470_3400_1_633 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 593)) ec41470_3400_1_591

@[reducible] noncomputable def ec41470_3400_1_634 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1_603 p)

@[reducible] noncomputable def ec41470_3400_1_635 :
    Nat :=
  ec41470_3400_1_37 ec41470_3400_1_595

@[reducible] noncomputable def ec41470_3400_1_636 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 299)) ec41470_3400_1_581

@[reducible] noncomputable def ec41470_3400_1_637 :
    Nat :=
  ec41470_3400_1_45 ec41470_3400_1_579

@[reducible] noncomputable def ec41470_3400_1_639 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_3400_1_508 p) ec41470_3400_1_200

@[reducible] noncomputable def ec41470_3400_1_640 :
    Nat :=
  ec41470_3400_1_570 ec41470_3400_1_114

@[reducible] noncomputable def ec41470_3400_1_641 :
    Nat :=
  ec41470_3400_1_566 ec41470_3400_1_96

@[reducible] noncomputable def ec41470_3400_1_642 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1953196044831649394388800184242807518080000) ec41470_3400_1_619

@[reducible] noncomputable def ec41470_3400_1_643 :
    Nat :=
  ec41470_3400_1_545 ec41470_3400_1_164

@[reducible] noncomputable def ec41470_3400_1_644 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_3400_1_511 p) ec41470_3400_1_200

@[reducible] noncomputable def ec41470_3400_1_645 :
    Nat :=
  ec41470_3400_1_539 ec41470_3400_1_164

@[reducible] noncomputable def ec41470_3400_1_646 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_618

@[reducible] noncomputable def ec41470_3400_1_647 :
    Nat :=
  Nat.mul (nat_lit 10) ec41470_3400_1_611

@[reducible] noncomputable def ec41470_3400_1_648 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1382920) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1382920) ec41470_3400_1_109) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1382920) ec41470_3400_1_109 ec41470_3400_1_59 ec41470_3400_1_494

@[reducible] noncomputable def ec41470_3400_1_649 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19403257560140390905493542400) ec41470_3400_1_608

@[reducible] noncomputable def ec41470_3400_1_650 :
    Nat :=
  Nat.add ec41470_3400_1_364 ec41470_3400_1_455

@[reducible] noncomputable def ec41470_3400_1_651 :
    Nat :=
  ec41470_3400_1_573 ec41470_3400_1_114

@[reducible] noncomputable def ec41470_3400_1_652 :
    Nat :=
  ec41470_3400_1_577 ec41470_3400_1_96

@[reducible] noncomputable def ec41470_3400_1_653 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17874000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) ec41470_3400_1_120) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17874000) ec41470_3400_1_120 ec41470_3400_1_62 ec41470_3400_1_493

@[reducible] noncomputable def ec41470_3400_1_654 :
    Nat :=
  ec41470_3400_1_14 ec41470_3400_1_613

@[reducible] noncomputable def ec41470_3400_1_655 :
    Nat :=
  ec41470_3400_1_8 ec41470_3400_1_610

@[reducible] noncomputable def ec41470_3400_1_656 :
    Nat :=
  ec41470_3400_1_45 ec41470_3400_1_626

@[reducible] noncomputable def ec41470_3400_1_657 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1_174 ec41470_3400_1_477 (ec41470_3400_1_156 p)

@[reducible] noncomputable def ec41470_3400_1_658 :
    Nat :=
  ec41470_3400_1_37 ec41470_3400_1_615

@[reducible] noncomputable def ec41470_3400_1_659 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 6298250)) ec41470_3400_1_616

@[reducible] noncomputable def ec41470_3400_1_660 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec41470_3400_1_219 ec41470_3400_1_531

@[reducible] noncomputable def ec41470_3400_1_661 :
    Nat :=
  ec41470_3400_1_570 ec41470_3400_1_199

@[reducible] noncomputable def ec41470_3400_1_662 :
    Nat :=
  Nat.mul (nat_lit 10) ec41470_3400_1_640

@[reducible] noncomputable def ec41470_3400_1_663 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) (nat_lit 1) (ec41470_3400_1_603 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 44))

@[reducible] noncomputable def ec41470_3400_1_664 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1953196044831649394388800184242807518080000) ec41470_3400_1_642

@[reducible] noncomputable def ec41470_3400_1_665 :
    Nat :=
  Nat.add ec41470_3400_1_482 ec41470_3400_1_377

@[reducible] noncomputable def ec41470_3400_1_666 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19403257560140390905493542400) ec41470_3400_1_649

@[reducible] noncomputable def ec41470_3400_1_667 :
    Nat :=
  ec41470_3400_1_577 ec41470_3400_1_157

@[reducible] noncomputable def ec41470_3400_1_668 :
    Nat :=
  Nat.add ec41470_3400_1_371 ec41470_3400_1_471

@[reducible] noncomputable def ec41470_3400_1_669 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → OAI.NumberTheory.ABC.Effective.Fold.Plan p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1953196044831649394388800184242807518080000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1953196044831649394388800184242807518080000) ec41470_3400_1_90) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1953196044831649394388800184242807518080000) ec41470_3400_1_90 ec41470_3400_1_140 (ec41470_3400_1_492 p r)

@[reducible] noncomputable def ec41470_3400_1_670 :
    Nat :=
  ec41470_3400_1_573 ec41470_3400_1_199

@[reducible] noncomputable def ec41470_3400_1_671 :
    Nat :=
  Nat.add ec41470_3400_1_427 ec41470_3400_1_449

@[reducible] noncomputable def ec41470_3400_1_672 :
    Nat :=
  ec41470_3400_1_566 ec41470_3400_1_157

@[reducible] noncomputable def ec41470_3400_1_673 :
    Nat :=
  Nat.mul (nat_lit 10) ec41470_3400_1_652

@[reducible] noncomputable def ec41470_3400_1_674 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → OAI.NumberTheory.ABC.Effective.Fold.Plan p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 19403257560140390905493542400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19403257560140390905493542400) ec41470_3400_1_105) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 19403257560140390905493542400) ec41470_3400_1_105 (ec41470_3400_1_148 p r) ec41470_3400_1_488

@[reducible] noncomputable def ec41470_3400_1_675 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → OAI.NumberTheory.ABC.Effective.Fold.Plan p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 976598022415821463316910285784542982988800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_108) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_108 (ec41470_3400_1_148 p r) ec41470_3400_1_489

@[reducible] noncomputable def ec41470_3400_1_676 :
    Nat :=
  ec41470_3400_1_545 ec41470_3400_1_273

@[reducible] noncomputable def ec41470_3400_1_677 :
    Nat :=
  ec41470_3400_1_539 ec41470_3400_1_273

@[reducible] noncomputable def ec41470_3400_1_678 :
    Nat :=
  Nat.add ec41470_3400_1_464 ec41470_3400_1_394

@[reducible] noncomputable def ec41470_3400_1_679 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_646

@[reducible] noncomputable def ec41470_3400_1_682 :
    Nat :=
  ec41470_3400_1_14 ec41470_3400_1_650

@[reducible] noncomputable def ec41470_3400_1_683 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1_657 p)

@[reducible] noncomputable def ec41470_3400_1_686 :
    Nat :=
  ec41470_3400_1_539 ec41470_3400_1_315

@[reducible] noncomputable def ec41470_3400_1_687 :
    Nat :=
  ec41470_3400_1_573 ec41470_3400_1_254

@[reducible] noncomputable def ec41470_3400_1_688 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19403257560140390905493542400) ec41470_3400_1_666

@[reducible] noncomputable def ec41470_3400_1_689 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1953196044831649394388800184242807518080000) ec41470_3400_1_664

@[reducible] noncomputable def ec41470_3400_1_690 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1_20 (ec41470_3400_1_657 p)

@[reducible] noncomputable def ec41470_3400_1_691 :
    Nat :=
  ec41470_3400_1_577 ec41470_3400_1_235

@[reducible] noncomputable def ec41470_3400_1_692 :
    Nat :=
  ec41470_3400_1_570 ec41470_3400_1_254

@[reducible] noncomputable def ec41470_3400_1_693 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1_609 p ec41470_3400_1_140

@[reducible] noncomputable def ec41470_3400_1_694 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_3400_1_683 p)

@[reducible] noncomputable def ec41470_3400_1_695 :
    Nat :=
  ec41470_3400_1_545 ec41470_3400_1_315

@[reducible] noncomputable def ec41470_3400_1_696 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_679

@[reducible] noncomputable def ec41470_3400_1_697 :
    Nat :=
  ec41470_3400_1_566 ec41470_3400_1_235

@[reducible] noncomputable def ec41470_3400_1_699 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 8191)) ec41470_3400_1_678

@[reducible] noncomputable def ec41470_3400_1_700 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 4095)) ec41470_3400_1_665

@[reducible] noncomputable def ec41470_3400_1_701 :
    Nat :=
  ec41470_3400_1_8 ec41470_3400_1_668

@[reducible] noncomputable def ec41470_3400_1_703 :
    Nat :=
  Nat.mul (nat_lit 10) ec41470_3400_1_691

@[reducible] noncomputable def ec41470_3400_1_704 :
    Nat :=
  ec41470_3400_1_577 ec41470_3400_1_326

@[reducible] noncomputable def ec41470_3400_1_705 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19403257560140390905493542400) ec41470_3400_1_688

@[reducible] noncomputable def ec41470_3400_1_706 :
    Nat :=
  Nat.mul (nat_lit 100) ec41470_3400_1_686

@[reducible] noncomputable def ec41470_3400_1_707 :
    Nat :=
  ec41470_3400_1_539 ec41470_3400_1_389

@[reducible] noncomputable def ec41470_3400_1_708 :
    Nat :=
  ec41470_3400_1_566 ec41470_3400_1_326

@[reducible] noncomputable def ec41470_3400_1_709 :
    Nat :=
  Nat.mul (nat_lit 256) ec41470_3400_1_687

@[reducible] noncomputable def ec41470_3400_1_710 :
    Nat :=
  Nat.mul (nat_lit 10) ec41470_3400_1_692

@[reducible] noncomputable def ec41470_3400_1_711 :
    Nat :=
  Nat.mul (nat_lit 594) ec41470_3400_1_695

@[reducible] noncomputable def ec41470_3400_1_712 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1953196044831649394388800184242807518080000) ec41470_3400_1_689

@[reducible] noncomputable def ec41470_3400_1_713 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36) (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1_3 (ec41470_3400_1_657 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 36))

@[reducible] noncomputable def ec41470_3400_1_714 :
    Nat :=
  ec41470_3400_1_573 ec41470_3400_1_305

@[reducible] noncomputable def ec41470_3400_1_715 :
    Nat :=
  Nat.mul (nat_lit 8) ec41470_3400_1_686

@[reducible] noncomputable def ec41470_3400_1_716 :
    Nat :=
  ec41470_3400_1_545 ec41470_3400_1_389

@[reducible] noncomputable def ec41470_3400_1_717 :
    Nat :=
  Nat.mul (nat_lit 256) ec41470_3400_1_697

@[reducible] noncomputable def ec41470_3400_1_718 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) ec41470_3400_1_49) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) ec41470_3400_1_49 ec41470_3400_1_503 ec41470_3400_1_333

@[reducible] noncomputable def ec41470_3400_1_719 :
    Nat :=
  ec41470_3400_1_570 ec41470_3400_1_305

@[reducible] noncomputable def ec41470_3400_1_720 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1_690 p)

@[reducible] noncomputable def ec41470_3400_1_721 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_696

@[reducible] noncomputable def ec41470_3400_1_722 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_3400_1_506 p) (ec41470_3400_1_437 p)

@[reducible] noncomputable def ec41470_3400_1_723 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1_378 (ec41470_3400_1_553 p)

@[reducible] noncomputable def ec41470_3400_1_728 :
    Nat :=
  ec41470_3400_1_570 ec41470_3400_1_363

@[reducible] noncomputable def ec41470_3400_1_729 :
    Nat :=
  Nat.mul (nat_lit 10) ec41470_3400_1_716

@[reducible] noncomputable def ec41470_3400_1_730 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1_174 (ec41470_3400_1_461 p) (ec41470_3400_1_405 p)

@[reducible] noncomputable def ec41470_3400_1_732 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19403257560140390905493542400) ec41470_3400_1_705

@[reducible] noncomputable def ec41470_3400_1_733 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_721

@[reducible] noncomputable def ec41470_3400_1_734 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1953196044831649394388800184242807518080000) ec41470_3400_1_712

@[reducible] noncomputable def ec41470_3400_1_735 :
    Nat :=
  ec41470_3400_1_539 ec41470_3400_1_421

@[reducible] noncomputable def ec41470_3400_1_736 :
    Nat :=
  ec41470_3400_1_573 ec41470_3400_1_363

@[reducible] noncomputable def ec41470_3400_1_737 :
    Nat :=
  ec41470_3400_1_577 ec41470_3400_1_368

@[reducible] noncomputable def ec41470_3400_1_738 :
    Nat :=
  ec41470_3400_1_545 ec41470_3400_1_421

@[reducible] noncomputable def ec41470_3400_1_739 :
    Nat :=
  Nat.mul (nat_lit 256) ec41470_3400_1_707

@[reducible] noncomputable def ec41470_3400_1_740 :
    Nat :=
  ec41470_3400_1_566 ec41470_3400_1_368

@[reducible] noncomputable def ec41470_3400_1_741 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 90886812) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 90886812) ec41470_3400_1_17) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 90886812) ec41470_3400_1_17 (ec41470_3400_1_538 p) ec41470_3400_1_340

@[reducible] noncomputable def ec41470_3400_1_742 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 90939804) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 90939804) ec41470_3400_1_28) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 90939804) ec41470_3400_1_28 (ec41470_3400_1_538 p) ec41470_3400_1_302

@[reducible] noncomputable def ec41470_3400_1_744 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7346224) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7346224) ec41470_3400_1_36) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7346224) ec41470_3400_1_36 (ec41470_3400_1_538 p) ec41470_3400_1_303

@[reducible] noncomputable def ec41470_3400_1_745 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 90874012) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 90874012) ec41470_3400_1_29) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 90874012) ec41470_3400_1_29 (ec41470_3400_1_538 p) ec41470_3400_1_297

@[reducible] noncomputable def ec41470_3400_1_746 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5240600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5240600) ec41470_3400_1_33) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5240600) ec41470_3400_1_33 (ec41470_3400_1_543 p) ec41470_3400_1_330

@[reducible] noncomputable def ec41470_3400_1_747 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17763960) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17763960) ec41470_3400_1_50) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17763960) ec41470_3400_1_50 (ec41470_3400_1_538 p) ec41470_3400_1_314

@[reducible] noncomputable def ec41470_3400_1_748 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1382920) ec41470_3400_1_196 ec41470_3400_1_648

@[reducible] noncomputable def ec41470_3400_1_751 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) ec41470_3400_1_44) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) ec41470_3400_1_44 (OAI.NumberTheory.ABC.Effective.Params.H p) (ec41470_3400_1_663 p)

@[reducible] noncomputable def ec41470_3400_1_754 :
    Nat :=
  Nat.mul (nat_lit 8) ec41470_3400_1_740

@[reducible] noncomputable def ec41470_3400_1_757 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1_730 p)

@[reducible] noncomputable def ec41470_3400_1_758 :
    Nat :=
  Nat.mul (nat_lit 100) ec41470_3400_1_736

@[reducible] noncomputable def ec41470_3400_1_759 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19403257560140390905493542400) ec41470_3400_1_732

@[reducible] noncomputable def ec41470_3400_1_760 :
    Nat :=
  Nat.mul (nat_lit 2) ec41470_3400_1_736

@[reducible] noncomputable def ec41470_3400_1_761 :
    Nat :=
  ec41470_3400_1_539 ec41470_3400_1_451

@[reducible] noncomputable def ec41470_3400_1_762 :
    Nat :=
  ec41470_3400_1_566 ec41470_3400_1_414

@[reducible] noncomputable def ec41470_3400_1_763 :
    Nat :=
  Nat.mul (nat_lit 100) ec41470_3400_1_740

@[reducible] noncomputable def ec41470_3400_1_764 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1953196044831649394388800184242807518080000) ec41470_3400_1_734

@[reducible] noncomputable def ec41470_3400_1_765 :
    Nat :=
  Nat.mul (nat_lit 594) ec41470_3400_1_737

@[reducible] noncomputable def ec41470_3400_1_767 :
    Nat :=
  ec41470_3400_1_573 ec41470_3400_1_420

@[reducible] noncomputable def ec41470_3400_1_768 :
    Nat :=
  ec41470_3400_1_577 ec41470_3400_1_414

@[reducible] noncomputable def ec41470_3400_1_769 :
    Nat :=
  Nat.mul (nat_lit 214) ec41470_3400_1_735

@[reducible] noncomputable def ec41470_3400_1_770 :
    Nat :=
  Nat.mul (nat_lit 594) ec41470_3400_1_728

@[reducible] noncomputable def ec41470_3400_1_771 :
    Nat :=
  ec41470_3400_1_545 ec41470_3400_1_451

@[reducible] noncomputable def ec41470_3400_1_772 :
    Nat :=
  ec41470_3400_1_570 ec41470_3400_1_420

@[reducible] noncomputable def ec41470_3400_1_773 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_733

@[reducible] noncomputable def ec41470_3400_1_774 :
    Nat :=
  Nat.mul (nat_lit 300) ec41470_3400_1_738

@[reducible] noncomputable def ec41470_3400_1_775 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1_236 (ec41470_3400_1_603 p) (ec41470_3400_1_87 p)

@[reducible] noncomputable def ec41470_3400_1_776 :
    Nat :=
  ec41470_3400_1_577 ec41470_3400_1_443

@[reducible] noncomputable def ec41470_3400_1_777 :
    Nat :=
  ec41470_3400_1_573 ec41470_3400_1_453

@[reducible] noncomputable def ec41470_3400_1_778 :
    Nat :=
  ec41470_3400_1_545 ec41470_3400_1_483

@[reducible] noncomputable def ec41470_3400_1_779 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19403257560140390905493542400) ec41470_3400_1_759

@[reducible] noncomputable def ec41470_3400_1_780 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_773

@[reducible] noncomputable def ec41470_3400_1_781 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1_174 (ec41470_3400_1_603 p) (ec41470_3400_1_218 p)

@[reducible] noncomputable def ec41470_3400_1_782 :
    Nat :=
  ec41470_3400_1_539 ec41470_3400_1_483

@[reducible] noncomputable def ec41470_3400_1_783 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1953196044831649394388800184242807518080000) ec41470_3400_1_764

@[reducible] noncomputable def ec41470_3400_1_784 :
    Nat :=
  ec41470_3400_1_566 ec41470_3400_1_443

@[reducible] noncomputable def ec41470_3400_1_785 :
    Nat :=
  ec41470_3400_1_570 ec41470_3400_1_453

@[reducible] noncomputable def ec41470_3400_1_788 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17874000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) ec41470_3400_1_194) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17874000) ec41470_3400_1_194 ec41470_3400_1_59 ec41470_3400_1_653

@[reducible] noncomputable def ec41470_3400_1_790 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec41470_3400_1_117 ec41470_3400_1_718

@[reducible] noncomputable def ec41470_3400_1_791 :
    Nat :=
  ec41470_3400_1_577 ec41470_3400_1_465

@[reducible] noncomputable def ec41470_3400_1_792 :
    Nat :=
  ec41470_3400_1_570 ec41470_3400_1_480

@[reducible] noncomputable def ec41470_3400_1_793 :
    Nat :=
  ec41470_3400_1_566 ec41470_3400_1_465

@[reducible] noncomputable def ec41470_3400_1_794 :
    Nat :=
  ec41470_3400_1_539 ec41470_3400_1_497

@[reducible] noncomputable def ec41470_3400_1_795 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19403257560140390905493542400) ec41470_3400_1_779

@[reducible] noncomputable def ec41470_3400_1_796 :
    Nat :=
  Nat.mul (nat_lit 214) ec41470_3400_1_777

@[reducible] noncomputable def ec41470_3400_1_797 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1953196044831649394388800184242807518080000) ec41470_3400_1_783

@[reducible] noncomputable def ec41470_3400_1_799 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_780

@[reducible] noncomputable def ec41470_3400_1_800 :
    Nat :=
  Nat.mul (nat_lit 300) ec41470_3400_1_776

@[reducible] noncomputable def ec41470_3400_1_801 :
    Nat :=
  Nat.mul (nat_lit 214) ec41470_3400_1_784

@[reducible] noncomputable def ec41470_3400_1_802 :
    Nat :=
  ec41470_3400_1_545 ec41470_3400_1_497

@[reducible] noncomputable def ec41470_3400_1_803 :
    Nat :=
  Nat.mul (nat_lit 300) ec41470_3400_1_785

@[reducible] noncomputable def ec41470_3400_1_804 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1_781 p)

@[reducible] noncomputable def ec41470_3400_1_806 :
    Nat :=
  ec41470_3400_1_573 ec41470_3400_1_480

@[reducible] noncomputable def ec41470_3400_1_807 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1_567 (ec41470_3400_1_470 p)

@[reducible] noncomputable def ec41470_3400_1_808 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → OAI.NumberTheory.ABC.Effective.Fold.Plan p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1953196044831649394388800184242807518080000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1953196044831649394388800184242807518080000) ec41470_3400_1_168) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1953196044831649394388800184242807518080000) ec41470_3400_1_168 ec41470_3400_1_61 (ec41470_3400_1_669 p r)

@[reducible] noncomputable def ec41470_3400_1_809 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → OAI.NumberTheory.ABC.Effective.Fold.Plan p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 19403257560140390905493542400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19403257560140390905493542400) ec41470_3400_1_197) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 19403257560140390905493542400) ec41470_3400_1_197 ec41470_3400_1_61 (ec41470_3400_1_674 p r)

@[reducible] noncomputable def ec41470_3400_1_810 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → OAI.NumberTheory.ABC.Effective.Fold.Plan p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 976598022415821463316910285784542982988800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_167) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_167 ec41470_3400_1_61 (ec41470_3400_1_675 p r)

@[reducible] noncomputable def ec41470_3400_1_814 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1_807 p)

@[reducible] noncomputable def ec41470_3400_1_815 :
    Nat :=
  ec41470_3400_1_570 ec41470_3400_1_501

@[reducible] noncomputable def ec41470_3400_1_816 :
    Nat :=
  ec41470_3400_1_573 ec41470_3400_1_501

@[reducible] noncomputable def ec41470_3400_1_818 :
    Nat :=
  ec41470_3400_1_577 ec41470_3400_1_505

@[reducible] noncomputable def ec41470_3400_1_819 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_799

@[reducible] noncomputable def ec41470_3400_1_820 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44) ec41470_3400_1_95 (ec41470_3400_1_751 p)

@[reducible] noncomputable def ec41470_3400_1_821 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19403257560140390905493542400) ec41470_3400_1_795

@[reducible] noncomputable def ec41470_3400_1_822 :
    Nat :=
  ec41470_3400_1_566 ec41470_3400_1_505

@[reducible] noncomputable def ec41470_3400_1_824 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1953196044831649394388800184242807518080000) ec41470_3400_1_797

@[reducible] noncomputable def ec41470_3400_1_825 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) ec41470_3400_1_116) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) ec41470_3400_1_116 ec41470_3400_1_503 ec41470_3400_1_491

@[reducible] noncomputable def ec41470_3400_1_826 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) ec41470_3400_1_93) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) ec41470_3400_1_93 ec41470_3400_1_503 ec41470_3400_1_487

@[reducible] noncomputable def ec41470_3400_1_827 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36) ec41470_3400_1_13) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1_100 (ec41470_3400_1_156 p) (ec41470_3400_1_713 p)

@[reducible] noncomputable def ec41470_3400_1_828 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36) ec41470_3400_1_13) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1_100 (ec41470_3400_1_657 p) (ec41470_3400_1_336 p)

@[reducible] noncomputable def ec41470_3400_1_829 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1_567 (ec41470_3400_1_511 p)

@[reducible] noncomputable def ec41470_3400_1_830 :
    Nat :=
  ec41470_3400_1_573 ec41470_3400_1_532

@[reducible] noncomputable def ec41470_3400_1_831 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_819

@[reducible] noncomputable def ec41470_3400_1_832 :
    Nat :=
  Nat.add ec41470_3400_1_654 ec41470_3400_1_438

@[reducible] noncomputable def ec41470_3400_1_833 :
    Nat :=
  ec41470_3400_1_566 ec41470_3400_1_516

@[reducible] noncomputable def ec41470_3400_1_834 :
    Nat :=
  ec41470_3400_1_570 ec41470_3400_1_532

@[reducible] noncomputable def ec41470_3400_1_836 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19403257560140390905493542400) ec41470_3400_1_821

@[reducible] noncomputable def ec41470_3400_1_837 :
    Nat :=
  ec41470_3400_1_577 ec41470_3400_1_516

@[reducible] noncomputable def ec41470_3400_1_838 :
    Nat :=
  Nat.add ec41470_3400_1_671 ec41470_3400_1_407

@[reducible] noncomputable def ec41470_3400_1_839 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1953196044831649394388800184242807518080000) ec41470_3400_1_824

@[reducible] noncomputable def ec41470_3400_1_840 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1_829 p)

@[reducible] noncomputable def ec41470_3400_1_841 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_831

@[reducible] noncomputable def ec41470_3400_1_842 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 90886812) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 90886812) ec41470_3400_1_96) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 90886812) ec41470_3400_1_96 ec41470_3400_1_58 (ec41470_3400_1_741 p)

@[reducible] noncomputable def ec41470_3400_1_843 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1953196044831649394388800184242807518080000) ec41470_3400_1_839

@[reducible] noncomputable def ec41470_3400_1_844 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1_174 (ec41470_3400_1_723 p) ec41470_3400_1_140

@[reducible] noncomputable def ec41470_3400_1_845 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 90939804) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 90939804) ec41470_3400_1_114) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 90939804) ec41470_3400_1_114 ec41470_3400_1_58 (ec41470_3400_1_742 p)

@[reducible] noncomputable def ec41470_3400_1_846 :
    Nat :=
  Nat.add ec41470_3400_1_682 ec41470_3400_1_436

@[reducible] noncomputable def ec41470_3400_1_847 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19403257560140390905493542400) ec41470_3400_1_836

@[reducible] noncomputable def ec41470_3400_1_848 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 90874012) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 90874012) ec41470_3400_1_85) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 90874012) ec41470_3400_1_85 ec41470_3400_1_58 (ec41470_3400_1_745 p)

@[reducible] noncomputable def ec41470_3400_1_849 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_3400_1_544 p) (ec41470_3400_1_580 p)

@[reducible] noncomputable def ec41470_3400_1_850 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) ec41470_3400_1_5) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) ec41470_3400_1_5 ec41470_3400_1_702 ec41470_3400_1_319

@[reducible] noncomputable def ec41470_3400_1_851 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 127999)) ec41470_3400_1_838

@[reducible] noncomputable def ec41470_3400_1_852 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1953196044831649394388800184242807518080000) ec41470_3400_1_843

@[reducible] noncomputable def ec41470_3400_1_853 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19403257560140390905493542400) ec41470_3400_1_847

@[reducible] noncomputable def ec41470_3400_1_854 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_841

@[reducible] noncomputable def ec41470_3400_1_855 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7346224) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7346224) ec41470_3400_1_121) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7346224) ec41470_3400_1_121 (ec41470_3400_1_180 p) (ec41470_3400_1_744 p)

@[reducible] noncomputable def ec41470_3400_1_857 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5240600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5240600) ec41470_3400_1_88) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5240600) ec41470_3400_1_88 (ec41470_3400_1_180 p) (ec41470_3400_1_746 p)

@[reducible] noncomputable def ec41470_3400_1_859 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) ec41470_3400_1_11) :=
  ec41470_3400_1_80 ec41470_3400_1_725 ec41470_3400_1_306

@[reducible] noncomputable def ec41470_3400_1_860 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1_609 p (ec41470_3400_1_553 p)

@[reducible] noncomputable def ec41470_3400_1_865 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_854

@[reducible] noncomputable def ec41470_3400_1_866 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19403257560140390905493542400) ec41470_3400_1_853

@[reducible] noncomputable def ec41470_3400_1_867 :
    Nat :=
  Nat.add ec41470_3400_1_462 ec41470_3400_1_699

@[reducible] noncomputable def ec41470_3400_1_868 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1953196044831649394388800184242807518080000) ec41470_3400_1_852

@[reducible] noncomputable def ec41470_3400_1_869 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17874000) ec41470_3400_1_232 ec41470_3400_1_788

@[reducible] noncomputable def ec41470_3400_1_870 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1_170 (ec41470_3400_1_828 p)

@[reducible] noncomputable def ec41470_3400_1_873 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25440120) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25440120) ec41470_3400_1_86) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25440120) ec41470_3400_1_86 (ec41470_3400_1_543 p) ec41470_3400_1_540

@[reducible] noncomputable def ec41470_3400_1_879 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17763960) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17763960) ec41470_3400_1_106) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17763960) ec41470_3400_1_106 ec41470_3400_1_219 (ec41470_3400_1_747 p)

@[reducible] noncomputable def ec41470_3400_1_880 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1_170 (ec41470_3400_1_827 p)

@[reducible] noncomputable def ec41470_3400_1_883 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1_860 p)

@[reducible] noncomputable def ec41470_3400_1_885 :
    Nat :=
  Nat.add ec41470_3400_1_588 ec41470_3400_1_600

@[reducible] noncomputable def ec41470_3400_1_890 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 503944) ec41470_3400_1_175 ec41470_3400_1_825

@[reducible] noncomputable def ec41470_3400_1_894 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_865

@[reducible] noncomputable def ec41470_3400_1_895 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19403257560140390905493542400) ec41470_3400_1_866

@[reducible] noncomputable def ec41470_3400_1_897 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1076) ec41470_3400_1_161 ec41470_3400_1_826

@[reducible] noncomputable def ec41470_3400_1_899 :
    Nat :=
  Nat.add ec41470_3400_1_490 ec41470_3400_1_700

@[reducible] noncomputable def ec41470_3400_1_901 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1953196044831649394388800184242807518080000) ec41470_3400_1_868

@[reducible] noncomputable def ec41470_3400_1_909 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19403257560140390905493542400) ec41470_3400_1_895

@[reducible] noncomputable def ec41470_3400_1_911 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec41470_3400_1_110 ec41470_3400_1_850

@[reducible] noncomputable def ec41470_3400_1_912 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_894

@[reducible] noncomputable def ec41470_3400_1_914 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1953196044831649394388800184242807518080000) ec41470_3400_1_901

@[reducible] noncomputable def ec41470_3400_1_917 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1953196044831649394388800184242807518080000) ec41470_3400_1_914

@[reducible] noncomputable def ec41470_3400_1_918 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_912

@[reducible] noncomputable def ec41470_3400_1_919 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19403257560140390905493542400) ec41470_3400_1_909

@[reducible] noncomputable def ec41470_3400_1_920 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7346224) ec41470_3400_1_163 (ec41470_3400_1_855 p)

@[reducible] noncomputable def ec41470_3400_1_923 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1953196044831649394388800184242807518080000) ec41470_3400_1_917

@[reducible] noncomputable def ec41470_3400_1_924 :
    Nat :=
  Nat.add ec41470_3400_1_677 ec41470_3400_1_620

@[reducible] noncomputable def ec41470_3400_1_925 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19403257560140390905493542400) ec41470_3400_1_919

@[reducible] noncomputable def ec41470_3400_1_927 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5240600) ec41470_3400_1_190 (ec41470_3400_1_857 p)

@[reducible] noncomputable def ec41470_3400_1_928 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_918

@[reducible] noncomputable def ec41470_3400_1_940 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) ec41470_3400_1_97) :=
  ec41470_3400_1_169 ec41470_3400_1_62 ec41470_3400_1_859

@[reducible] noncomputable def ec41470_3400_1_941 :
    Nat :=
  Nat.add ec41470_3400_1_695 ec41470_3400_1_620

@[reducible] noncomputable def ec41470_3400_1_942 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → OAI.NumberTheory.ABC.Effective.Fold.Plan p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 90886812) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 90886812) ec41470_3400_1_157) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 90886812) ec41470_3400_1_157 (ec41470_3400_1_115 p r) (ec41470_3400_1_842 p)

@[reducible] noncomputable def ec41470_3400_1_943 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → OAI.NumberTheory.ABC.Effective.Fold.Plan p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 90939804) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 90939804) ec41470_3400_1_199) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 90939804) ec41470_3400_1_199 (ec41470_3400_1_115 p r) (ec41470_3400_1_845 p)

@[reducible] noncomputable def ec41470_3400_1_944 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19403257560140390905493542400) ec41470_3400_1_925

@[reducible] noncomputable def ec41470_3400_1_945 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_928

@[reducible] noncomputable def ec41470_3400_1_946 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1953196044831649394388800184242807518080000) ec41470_3400_1_923

@[reducible] noncomputable def ec41470_3400_1_947 :
    Nat :=
  Nat.add ec41470_3400_1_590 ec41470_3400_1_706

@[reducible] noncomputable def ec41470_3400_1_948 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1_174 (ec41470_3400_1_424 (ec41470_3400_1_509 p)) (ec41470_3400_1_514 p)

@[reducible] noncomputable def ec41470_3400_1_949 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_945

@[reducible] noncomputable def ec41470_3400_1_951 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19403257560140390905493542400) ec41470_3400_1_944

@[reducible] noncomputable def ec41470_3400_1_952 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1953196044831649394388800184242807518080000) ec41470_3400_1_946

@[reducible] noncomputable def ec41470_3400_1_953 :
    Nat :=
  ec41470_3400_1_18 ec41470_3400_1_947

@[reducible] noncomputable def ec41470_3400_1_954 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1_567 (ec41470_3400_1_775 p)

@[reducible] noncomputable def ec41470_3400_1_955 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) ec41470_3400_1_97) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1_169 ec41470_3400_1_725 (ec41470_3400_1_530 p)

@[reducible] noncomputable def ec41470_3400_1_956 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1_948 p)

@[reducible] noncomputable def ec41470_3400_1_957 :
    Nat :=
  ec41470_3400_1_52 ec41470_3400_1_941

@[reducible] noncomputable def ec41470_3400_1_958 :
    Nat :=
  Nat.add ec41470_3400_1_774 ec41470_3400_1_598

@[reducible] noncomputable def ec41470_3400_1_959 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_949

@[reducible] noncomputable def ec41470_3400_1_960 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1953196044831649394388800184242807518080000) ec41470_3400_1_952

@[reducible] noncomputable def ec41470_3400_1_961 :
    Nat :=
  Nat.add ec41470_3400_1_645 ec41470_3400_1_715

@[reducible] noncomputable def ec41470_3400_1_962 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19403257560140390905493542400) ec41470_3400_1_951

@[reducible] noncomputable def ec41470_3400_1_963 :
    Nat :=
  Nat.add ec41470_3400_1_714 ec41470_3400_1_651

@[reducible] noncomputable def ec41470_3400_1_964 :
    Nat :=
  Nat.add ec41470_3400_1_708 ec41470_3400_1_641

@[reducible] noncomputable def ec41470_3400_1_965 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1_954 p)

@[reducible] noncomputable def ec41470_3400_1_967 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1953196044831649394388800184242807518080000) ec41470_3400_1_960

@[reducible] noncomputable def ec41470_3400_1_968 :
    Nat :=
  Nat.add ec41470_3400_1_737 ec41470_3400_1_641

@[reducible] noncomputable def ec41470_3400_1_969 :
    Nat :=
  Nat.add ec41470_3400_1_627 ec41470_3400_1_758

@[reducible] noncomputable def ec41470_3400_1_970 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19403257560140390905493542400) ec41470_3400_1_962

@[reducible] noncomputable def ec41470_3400_1_971 :
    Nat :=
  Nat.add ec41470_3400_1_728 ec41470_3400_1_651

@[reducible] noncomputable def ec41470_3400_1_972 :
    Nat :=
  Nat.add ec41470_3400_1_622 ec41470_3400_1_763

@[reducible] noncomputable def ec41470_3400_1_973 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_959

@[reducible] noncomputable def ec41470_3400_1_974 :
    Nat :=
  ec41470_3400_1_32 ec41470_3400_1_958

@[reducible] noncomputable def ec41470_3400_1_978 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1953196044831649394388800184242807518080000) ec41470_3400_1_967

@[reducible] noncomputable def ec41470_3400_1_980 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_973

@[reducible] noncomputable def ec41470_3400_1_982 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19403257560140390905493542400) ec41470_3400_1_970

@[reducible] noncomputable def ec41470_3400_1_985 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  ec41470_3400_1_280 ec41470_3400_1_940

@[reducible] noncomputable def ec41470_3400_1_987 :
    Nat :=
  ec41470_3400_1_52 ec41470_3400_1_971

@[reducible] noncomputable def ec41470_3400_1_988 :
    Nat :=
  ec41470_3400_1_52 ec41470_3400_1_968

@[reducible] noncomputable def ec41470_3400_1_990 :
    Nat :=
  ec41470_3400_1_18 ec41470_3400_1_972

@[reducible] noncomputable def ec41470_3400_1_991 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 91278)) ec41470_3400_1_969

@[reducible] noncomputable def ec41470_3400_1_992 :
    Nat :=
  Nat.add ec41470_3400_1_676 ec41470_3400_1_769

@[reducible] noncomputable def ec41470_3400_1_993 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_980

@[reducible] noncomputable def ec41470_3400_1_994 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1953196044831649394388800184242807518080000) ec41470_3400_1_978

@[reducible] noncomputable def ec41470_3400_1_995 :
    Nat :=
  Nat.add ec41470_3400_1_800 ec41470_3400_1_617

@[reducible] noncomputable def ec41470_3400_1_996 :
    Nat :=
  Nat.add ec41470_3400_1_661 ec41470_3400_1_767

@[reducible] noncomputable def ec41470_3400_1_997 :
    Nat :=
  Nat.add ec41470_3400_1_803 ec41470_3400_1_623

@[reducible] noncomputable def ec41470_3400_1_998 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19403257560140390905493542400) ec41470_3400_1_982

@[reducible] noncomputable def ec41470_3400_1_1001 :
    Nat :=
  Nat.add ec41470_3400_1_670 ec41470_3400_1_760

@[reducible] noncomputable def ec41470_3400_1_1002 :
    Nat :=
  Nat.add ec41470_3400_1_672 ec41470_3400_1_754

@[reducible] noncomputable def ec41470_3400_1_1003 :
    Nat :=
  Nat.add ec41470_3400_1_667 ec41470_3400_1_762

@[reducible] noncomputable def ec41470_3400_1_1005 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_3400_1_956 p) (ec41470_3400_1_187 p)

@[reducible] noncomputable def ec41470_3400_1_1006 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19403257560140390905493542400) ec41470_3400_1_998

@[reducible] noncomputable def ec41470_3400_1_1007 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_993

@[reducible] noncomputable def ec41470_3400_1_1008 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1953196044831649394388800184242807518080000) ec41470_3400_1_994

@[reducible] noncomputable def ec41470_3400_1_1010 :
    Nat :=
  Nat.add ec41470_3400_1_647 ec41470_3400_1_802

@[reducible] noncomputable def ec41470_3400_1_1011 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1_280 (ec41470_3400_1_955 p)

@[reducible] noncomputable def ec41470_3400_1_1014 :
    Nat :=
  Nat.add ec41470_3400_1_711 ec41470_3400_1_739

@[reducible] noncomputable def ec41470_3400_1_1016 :
    Nat :=
  ec41470_3400_1_32 ec41470_3400_1_995

@[reducible] noncomputable def ec41470_3400_1_1018 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → OAI.NumberTheory.ABC.Effective.Fold.Plan p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 19403257560140390905493542400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19403257560140390905493542400) ec41470_3400_1_252) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 19403257560140390905493542400) ec41470_3400_1_252 ec41470_3400_1_503 (ec41470_3400_1_809 p r)

@[reducible] noncomputable def ec41470_3400_1_1019 :
    Nat :=
  ec41470_3400_1_32 ec41470_3400_1_992

@[reducible] noncomputable def ec41470_3400_1_1020 :
    Nat :=
  ec41470_3400_1_32 ec41470_3400_1_997

@[reducible] noncomputable def ec41470_3400_1_1023 :
    Nat :=
  ec41470_3400_1_32 ec41470_3400_1_996

@[reducible] noncomputable def ec41470_3400_1_1024 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1_174 (ec41470_3400_1_948 p) (ec41470_3400_1_102 p)

@[reducible] noncomputable def ec41470_3400_1_1025 :
    Nat :=
  ec41470_3400_1_32 ec41470_3400_1_1003

@[reducible] noncomputable def ec41470_3400_1_1026 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1953196044831649394388800184242807518080000) ec41470_3400_1_1008

@[reducible] noncomputable def ec41470_3400_1_1027 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_1007

@[reducible] noncomputable def ec41470_3400_1_1028 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19403257560140390905493542400) ec41470_3400_1_1006

@[reducible] noncomputable def ec41470_3400_1_1029 :
    Nat :=
  Nat.add ec41470_3400_1_765 ec41470_3400_1_717

@[reducible] noncomputable def ec41470_3400_1_1030 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_3400_1_757 p) (ec41470_3400_1_720 p)

@[reducible] noncomputable def ec41470_3400_1_1031 :
    Nat :=
  Nat.add ec41470_3400_1_770 ec41470_3400_1_709

@[reducible] noncomputable def ec41470_3400_1_1032 :
    Nat :=
  ec41470_3400_1_51 ec41470_3400_1_1014

@[reducible] noncomputable def ec41470_3400_1_1033 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → OAI.NumberTheory.ABC.Effective.Fold.Plan p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 90886812) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 90886812) ec41470_3400_1_235) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 90886812) ec41470_3400_1_235 ec41470_3400_1_67 (ec41470_3400_1_942 p r)

@[reducible] noncomputable def ec41470_3400_1_1034 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1_609 p (ec41470_3400_1_844 p)

@[reducible] noncomputable def ec41470_3400_1_1035 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1_1024 p)

@[reducible] noncomputable def ec41470_3400_1_1036 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → OAI.NumberTheory.ABC.Effective.Fold.Plan p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 90939804) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 90939804) ec41470_3400_1_254) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 90939804) ec41470_3400_1_254 ec41470_3400_1_67 (ec41470_3400_1_943 p r)

@[reducible] noncomputable def ec41470_3400_1_1037 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1_236 (ec41470_3400_1_730 p) (ec41470_3400_1_657 p)

@[reducible] noncomputable def ec41470_3400_1_1038 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → OAI.NumberTheory.ABC.Effective.Fold.Plan p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1953196044831649394388800184242807518080000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1953196044831649394388800184242807518080000) ec41470_3400_1_238) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1953196044831649394388800184242807518080000) ec41470_3400_1_238 (ec41470_3400_1_547 p) (ec41470_3400_1_808 p r)

@[reducible] noncomputable def ec41470_3400_1_1039 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → OAI.NumberTheory.ABC.Effective.Fold.Plan p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 976598022415821463316910285784542982988800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_268) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_268 (ec41470_3400_1_547 p) (ec41470_3400_1_810 p r)

@[reducible] noncomputable def ec41470_3400_1_1040 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_1027

@[reducible] noncomputable def ec41470_3400_1_1041 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1953196044831649394388800184242807518080000) ec41470_3400_1_1026

@[reducible] noncomputable def ec41470_3400_1_1042 :
    Nat :=
  Nat.add ec41470_3400_1_771 ec41470_3400_1_735

@[reducible] noncomputable def ec41470_3400_1_1043 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19403257560140390905493542400) ec41470_3400_1_1028

@[reducible] noncomputable def ec41470_3400_1_1044 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1_174 (ec41470_3400_1_730 p) (ec41470_3400_1_690 p)

@[reducible] noncomputable def ec41470_3400_1_1045 :
    Nat :=
  ec41470_3400_1_51 ec41470_3400_1_1031

@[reducible] noncomputable def ec41470_3400_1_1046 :
    Nat :=
  ec41470_3400_1_51 ec41470_3400_1_1029

@[reducible] noncomputable def ec41470_3400_1_1047 :
    Nat :=
  Nat.add ec41470_3400_1_719 ec41470_3400_1_796

@[reducible] noncomputable def ec41470_3400_1_1048 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_1040

@[reducible] noncomputable def ec41470_3400_1_1049 :
    Nat :=
  Nat.add ec41470_3400_1_673 ec41470_3400_1_837

@[reducible] noncomputable def ec41470_3400_1_1050 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1_1044 p)

@[reducible] noncomputable def ec41470_3400_1_1051 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19403257560140390905493542400) ec41470_3400_1_1043

@[reducible] noncomputable def ec41470_3400_1_1052 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1953196044831649394388800184242807518080000) ec41470_3400_1_1041

@[reducible] noncomputable def ec41470_3400_1_1053 :
    Nat :=
  Nat.add ec41470_3400_1_662 ec41470_3400_1_834

@[reducible] noncomputable def ec41470_3400_1_1054 :
    Nat :=
  Nat.add ec41470_3400_1_704 ec41470_3400_1_801

@[reducible] noncomputable def ec41470_3400_1_1055 :
    Nat :=
  ec41470_3400_1_23 ec41470_3400_1_1042

@[reducible] noncomputable def ec41470_3400_1_1056 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1953196044831649394388800184242807518080000) ec41470_3400_1_1052

@[reducible] noncomputable def ec41470_3400_1_1057 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19403257560140390905493542400) ec41470_3400_1_1051

@[reducible] noncomputable def ec41470_3400_1_1058 :
    Nat :=
  Nat.add ec41470_3400_1_729 ec41470_3400_1_794

@[reducible] noncomputable def ec41470_3400_1_1059 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17763960) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17763960) ec41470_3400_1_185) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17763960) ec41470_3400_1_185 ec41470_3400_1_503 (ec41470_3400_1_879 p)

@[reducible] noncomputable def ec41470_3400_1_1060 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25440120) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25440120) ec41470_3400_1_166) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25440120) ec41470_3400_1_166 ec41470_3400_1_503 (ec41470_3400_1_873 p)

@[reducible] noncomputable def ec41470_3400_1_1061 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_1048

@[reducible] noncomputable def ec41470_3400_1_1062 :
    Nat :=
  Nat.add ec41470_3400_1_778 ec41470_3400_1_761

@[reducible] noncomputable def ec41470_3400_1_1063 :
    Nat :=
  ec41470_3400_1_32 ec41470_3400_1_1054

@[reducible] noncomputable def ec41470_3400_1_1064 :
    Nat :=
  ec41470_3400_1_32 ec41470_3400_1_1047

@[reducible] noncomputable def ec41470_3400_1_1065 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_1061

@[reducible] noncomputable def ec41470_3400_1_1066 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1953196044831649394388800184242807518080000) ec41470_3400_1_1056

@[reducible] noncomputable def ec41470_3400_1_1067 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19403257560140390905493542400) ec41470_3400_1_1057

@[reducible] noncomputable def ec41470_3400_1_1068 :
    Nat :=
  Nat.add ec41470_3400_1_703 ec41470_3400_1_833

@[reducible] noncomputable def ec41470_3400_1_1069 :
    Nat :=
  Nat.add ec41470_3400_1_710 ec41470_3400_1_830

@[reducible] noncomputable def ec41470_3400_1_1070 :
    Nat :=
  ec41470_3400_1_23 ec41470_3400_1_1058

@[reducible] noncomputable def ec41470_3400_1_1071 :
    Nat :=
  ec41470_3400_1_23 ec41470_3400_1_1062

@[reducible] noncomputable def ec41470_3400_1_1072 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_3400_1_1050 p) ec41470_3400_1_57

@[reducible] noncomputable def ec41470_3400_1_1073 :
    Nat :=
  Nat.add ec41470_3400_1_791 ec41470_3400_1_784

@[reducible] noncomputable def ec41470_3400_1_1074 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1953196044831649394388800184242807518080000) ec41470_3400_1_1066

@[reducible] noncomputable def ec41470_3400_1_1075 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_1065

@[reducible] noncomputable def ec41470_3400_1_1076 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19403257560140390905493542400) ec41470_3400_1_1067

@[reducible] noncomputable def ec41470_3400_1_1077 :
    Nat :=
  Nat.add ec41470_3400_1_792 ec41470_3400_1_777

@[reducible] noncomputable def ec41470_3400_1_1078 :
    Nat :=
  Nat.add ec41470_3400_1_701 ec41470_3400_1_851

@[reducible] noncomputable def ec41470_3400_1_1079 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3400_1_1076

@[reducible] noncomputable def ec41470_3400_1_1080 :
    Nat :=
  ec41470_3400_1_23 ec41470_3400_1_1069

@[reducible] noncomputable def ec41470_3400_1_1081 :
    Nat :=
  ec41470_3400_1_23 ec41470_3400_1_1068

@[reducible] noncomputable def ec41470_3400_1_1082 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1_1076

@[reducible] noncomputable def ec41470_3400_1_1084 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_1075

@[reducible] noncomputable def ec41470_3400_1_1085 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1953196044831649394388800184242807518080000) ec41470_3400_1_1074

@[reducible] noncomputable def ec41470_3400_1_1086 :
    Nat :=
  ec41470_3400_1_1082 (nat_lit 1)

@[reducible] noncomputable def ec41470_3400_1_1087 :
    Nat :=
  ec41470_3400_1_1079 (nat_lit 1)

@[reducible] noncomputable def ec41470_3400_1_1088 :
    Nat :=
  ec41470_3400_1_23 ec41470_3400_1_1077

@[reducible] noncomputable def ec41470_3400_1_1089 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1_1084

@[reducible] noncomputable def ec41470_3400_1_1090 :
    Nat :=
  ec41470_3400_1_23 ec41470_3400_1_1073

@[reducible] noncomputable def ec41470_3400_1_1091 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3400_1_1084

@[reducible] noncomputable def ec41470_3400_1_1092 :
    Nat :=
  ec41470_3400_1_1079 ec41470_3400_1_46

@[reducible] noncomputable def ec41470_3400_1_1093 :
    Nat :=
  ec41470_3400_1_1091 (nat_lit 1)

@[reducible] noncomputable def ec41470_3400_1_1094 :
    Nat :=
  ec41470_3400_1_1089 (nat_lit 1)

@[reducible] noncomputable def ec41470_3400_1_1095 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1953196044831649394388800184242807518080000) ec41470_3400_1_1085

@[reducible] noncomputable def ec41470_3400_1_1096 :
    Nat :=
  ec41470_3400_1_1082 ec41470_3400_1_46

@[reducible] noncomputable def ec41470_3400_1_1097 :
    Nat :=
  Nat.add ec41470_3400_1_815 ec41470_3400_1_806

@[reducible] noncomputable def ec41470_3400_1_1098 :
    Nat :=
  Nat.add ec41470_3400_1_818 ec41470_3400_1_793

@[reducible] noncomputable def ec41470_3400_1_1099 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3400_1_1095

@[reducible] noncomputable def ec41470_3400_1_1100 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1_1095

@[reducible] noncomputable def ec41470_3400_1_1101 :
    Nat :=
  Nat.add (nat_lit 0) ec41470_3400_1_1096

@[reducible] noncomputable def ec41470_3400_1_1102 :
    Nat :=
  Nat.add ec41470_3400_1_643 ec41470_3400_1_924

@[reducible] noncomputable def ec41470_3400_1_1103 :
    Nat :=
  ec41470_3400_1_1089 ec41470_3400_1_24

@[reducible] noncomputable def ec41470_3400_1_1104 :
    Nat :=
  Nat.mul (nat_lit 18446744073709551616) ec41470_3400_1_1092

@[reducible] noncomputable def ec41470_3400_1_1105 :
    Nat :=
  ec41470_3400_1_1099 (nat_lit 1)

@[reducible] noncomputable def ec41470_3400_1_1106 :
    Nat :=
  ec41470_3400_1_1100 (nat_lit 1)

@[reducible] noncomputable def ec41470_3400_1_1107 :
    Nat :=
  ec41470_3400_1_1091 ec41470_3400_1_24

@[reducible] noncomputable def ec41470_3400_1_1108 :
    Nat :=
  Nat.mul (nat_lit 70) ec41470_3400_1_1096

@[reducible] noncomputable def ec41470_3400_1_1109 :
    Nat :=
  ec41470_3400_1_1082 ec41470_3400_1_105

@[reducible] noncomputable def ec41470_3400_1_1110 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec41470_3400_1_1096

@[reducible] noncomputable def ec41470_3400_1_1111 :
    Nat :=
  ec41470_3400_1_1079 ec41470_3400_1_105

@[reducible] noncomputable def ec41470_3400_1_1116 :
    Nat :=
  ec41470_3400_1_23 ec41470_3400_1_1097

@[reducible] noncomputable def ec41470_3400_1_1117 :
    Nat :=
  ec41470_3400_1_23 ec41470_3400_1_1098

@[reducible] noncomputable def ec41470_3400_1_1118 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17763960) ec41470_3400_1_276 (ec41470_3400_1_1059 p)

@[reducible] noncomputable def ec41470_3400_1_1121 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25440120) ec41470_3400_1_275 (ec41470_3400_1_1060 p)

@[reducible] noncomputable def ec41470_3400_1_1124 :
    Nat :=
  ec41470_3400_1_1099 ec41470_3400_1_38

@[reducible] noncomputable def ec41470_3400_1_1125 :
    Nat :=
  Nat.mul (nat_lit 18446744073709551616) ec41470_3400_1_1107

@[reducible] noncomputable def ec41470_3400_1_1128 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec41470_3400_1_1103

@[reducible] noncomputable def ec41470_3400_1_1129 :
    Nat :=
  ec41470_3400_1_1089 ec41470_3400_1_108

@[reducible] noncomputable def ec41470_3400_1_1131 :
    Nat :=
  Nat.add ec41470_3400_1_585 ec41470_3400_1_961

@[reducible] noncomputable def ec41470_3400_1_1133 :
    Nat :=
  ec41470_3400_1_1100 ec41470_3400_1_38

@[reducible] noncomputable def ec41470_3400_1_1134 :
    Nat :=
  Nat.mul (nat_lit 70) ec41470_3400_1_1103

@[reducible] noncomputable def ec41470_3400_1_1135 :
    Nat :=
  Nat.add (nat_lit 0) ec41470_3400_1_1103

@[reducible] noncomputable def ec41470_3400_1_1136 :
    Nat :=
  ec41470_3400_1_1091 ec41470_3400_1_108

@[reducible] noncomputable def ec41470_3400_1_1138 :
    Nat :=
  ec41470_3400_1_1082 ec41470_3400_1_197

@[reducible] noncomputable def ec41470_3400_1_1142 :
    Nat :=
  ec41470_3400_1_1079 ec41470_3400_1_197

@[reducible] noncomputable def ec41470_3400_1_1146 :
    Nat :=
  ec41470_3400_1_32 ec41470_3400_1_1102

@[reducible] noncomputable def ec41470_3400_1_1147 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 4850814390035097720135458239)) ec41470_3400_1_1101

@[reducible] noncomputable def ec41470_3400_1_1148 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → OAI.NumberTheory.ABC.Effective.Fold.Plan p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 19403257560140390905493542400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19403257560140390905493542400) ec41470_3400_1_337) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 19403257560140390905493542400) ec41470_3400_1_337 (ec41470_3400_1_188 p) (ec41470_3400_1_1018 p r)

@[reducible] noncomputable def ec41470_3400_1_1149 :
    Nat :=
  ec41470_3400_1_1082 ec41470_3400_1_252

@[reducible] noncomputable def ec41470_3400_1_1150 :
    Nat :=
  ec41470_3400_1_1079 ec41470_3400_1_252

@[reducible] noncomputable def ec41470_3400_1_1151 :
    Nat :=
  ec41470_3400_1_1099 ec41470_3400_1_90

@[reducible] noncomputable def ec41470_3400_1_1152 :
    Nat :=
  ec41470_3400_1_1089 ec41470_3400_1_167

@[reducible] noncomputable def ec41470_3400_1_1153 :
    Nat :=
  Nat.mul (nat_lit 256) ec41470_3400_1_1142

@[reducible] noncomputable def ec41470_3400_1_1154 :
    Nat :=
  ec41470_3400_1_1100 ec41470_3400_1_90

@[reducible] noncomputable def ec41470_3400_1_1155 :
    Nat :=
  Nat.add ec41470_3400_1_637 ec41470_3400_1_953

@[reducible] noncomputable def ec41470_3400_1_1156 :
    Nat :=
  ec41470_3400_1_1091 ec41470_3400_1_167

@[reducible] noncomputable def ec41470_3400_1_1157 :
    Nat :=
  ec41470_3400_1_32 ec41470_3400_1_1131

@[reducible] noncomputable def ec41470_3400_1_1158 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 244149505603955365789498957592992565329919)) ec41470_3400_1_1135

@[reducible] noncomputable def ec41470_3400_1_1159 :
    Nat :=
  Nat.add (nat_lit 0) ec41470_3400_1_1154

@[reducible] noncomputable def ec41470_3400_1_1160 :
    Nat :=
  Nat.mul (nat_lit 406) ec41470_3400_1_1149

@[reducible] noncomputable def ec41470_3400_1_1161 :
    Nat :=
  ec41470_3400_1_1100 ec41470_3400_1_168

@[reducible] noncomputable def ec41470_3400_1_1162 :
    Nat :=
  ec41470_3400_1_1091 ec41470_3400_1_268

@[reducible] noncomputable def ec41470_3400_1_1163 :
    Nat :=
  ec41470_3400_1_1079 ec41470_3400_1_337

@[reducible] noncomputable def ec41470_3400_1_1164 :
    Nat :=
  Nat.mul (nat_lit 70) ec41470_3400_1_1154

@[reducible] noncomputable def ec41470_3400_1_1165 :
    Nat :=
  Nat.mul (nat_lit 256) ec41470_3400_1_1156

@[reducible] noncomputable def ec41470_3400_1_1166 :
    Nat :=
  ec41470_3400_1_1099 ec41470_3400_1_168

@[reducible] noncomputable def ec41470_3400_1_1167 :
    Nat :=
  ec41470_3400_1_1082 ec41470_3400_1_337

@[reducible] noncomputable def ec41470_3400_1_1168 :
    Nat :=
  Nat.mul (nat_lit 100) ec41470_3400_1_1150

@[reducible] noncomputable def ec41470_3400_1_1169 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec41470_3400_1_1154

@[reducible] noncomputable def ec41470_3400_1_1170 :
    Nat :=
  Nat.mul (nat_lit 595) ec41470_3400_1_1149

@[reducible] noncomputable def ec41470_3400_1_1171 :
    Nat :=
  Nat.mul (nat_lit 18446744073709551616) ec41470_3400_1_1151

@[reducible] noncomputable def ec41470_3400_1_1172 :
    Nat :=
  ec41470_3400_1_1089 ec41470_3400_1_268

@[reducible] noncomputable def ec41470_3400_1_1173 :
    Nat :=
  Nat.mul (nat_lit 65536) ec41470_3400_1_1162

@[reducible] noncomputable def ec41470_3400_1_1174 :
    Nat :=
  ec41470_3400_1_1091 ec41470_3400_1_300

@[reducible] noncomputable def ec41470_3400_1_1175 :
    Nat :=
  ec41470_3400_1_1100 ec41470_3400_1_238

@[reducible] noncomputable def ec41470_3400_1_1176 :
    Nat :=
  ec41470_3400_1_1079 ec41470_3400_1_388

@[reducible] noncomputable def ec41470_3400_1_1177 :
    Nat :=
  Nat.mul (nat_lit 256) ec41470_3400_1_1166

@[reducible] noncomputable def ec41470_3400_1_1178 :
    Nat :=
  ec41470_3400_1_1082 ec41470_3400_1_388

@[reducible] noncomputable def ec41470_3400_1_1179 :
    Nat :=
  ec41470_3400_1_1099 ec41470_3400_1_238

@[reducible] noncomputable def ec41470_3400_1_1180 :
    Nat :=
  ec41470_3400_1_1089 ec41470_3400_1_300

@[reducible] noncomputable def ec41470_3400_1_1181 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 488299011207912348517742818354349038960639)) ec41470_3400_1_1159

@[reducible] noncomputable def ec41470_3400_1_1182 :
    Nat :=
  ec41470_3400_1_1100 ec41470_3400_1_344

@[reducible] noncomputable def ec41470_3400_1_1183 :
    Nat :=
  Nat.add ec41470_3400_1_614 ec41470_3400_1_1001

@[reducible] noncomputable def ec41470_3400_1_1184 :
    Nat :=
  ec41470_3400_1_1091 ec41470_3400_1_390

@[reducible] noncomputable def ec41470_3400_1_1185 :
    Nat :=
  Nat.mul (nat_lit 100) ec41470_3400_1_1174

@[reducible] noncomputable def ec41470_3400_1_1186 :
    Nat :=
  ec41470_3400_1_1089 ec41470_3400_1_390

@[reducible] noncomputable def ec41470_3400_1_1187 :
    Nat :=
  ec41470_3400_1_1082 ec41470_3400_1_415

@[reducible] noncomputable def ec41470_3400_1_1188 :
    Nat :=
  ec41470_3400_1_1079 ec41470_3400_1_415

@[reducible] noncomputable def ec41470_3400_1_1189 :
    Nat :=
  ec41470_3400_1_1099 ec41470_3400_1_344

@[reducible] noncomputable def ec41470_3400_1_1190 :
    Nat :=
  Nat.mul (nat_lit 65536) ec41470_3400_1_1179

@[reducible] noncomputable def ec41470_3400_1_1191 :
    Nat :=
  Nat.mul (nat_lit 406) ec41470_3400_1_1180

@[reducible] noncomputable def ec41470_3400_1_1192 :
    Nat :=
  Nat.add ec41470_3400_1_612 ec41470_3400_1_1002

@[reducible] noncomputable def ec41470_3400_1_1193 :
    Nat :=
  ec41470_3400_1_1079 ec41470_3400_1_448

@[reducible] noncomputable def ec41470_3400_1_1194 :
    Nat :=
  Nat.add ec41470_3400_1_656 ec41470_3400_1_990

@[reducible] noncomputable def ec41470_3400_1_1195 :
    Nat :=
  Nat.mul (nat_lit 406) ec41470_3400_1_1182

@[reducible] noncomputable def ec41470_3400_1_1196 :
    Nat :=
  ec41470_3400_1_1091 ec41470_3400_1_425

@[reducible] noncomputable def ec41470_3400_1_1197 :
    Nat :=
  ec41470_3400_1_1089 ec41470_3400_1_425

@[reducible] noncomputable def ec41470_3400_1_1198 :
    Nat :=
  ec41470_3400_1_1082 ec41470_3400_1_448

@[reducible] noncomputable def ec41470_3400_1_1199 :
    Nat :=
  Nat.mul (nat_lit 100) ec41470_3400_1_1189

@[reducible] noncomputable def ec41470_3400_1_1200 :
    Nat :=
  ec41470_3400_1_1099 ec41470_3400_1_373

@[reducible] noncomputable def ec41470_3400_1_1201 :
    Nat :=
  ec41470_3400_1_1100 ec41470_3400_1_373

@[reducible] noncomputable def ec41470_3400_1_1202 :
    Nat :=
  Nat.add ec41470_3400_1_659 ec41470_3400_1_991

@[reducible] noncomputable def ec41470_3400_1_1203 :
    Nat :=
  Nat.mul (nat_lit 10000) ec41470_3400_1_1184

@[reducible] noncomputable def ec41470_3400_1_1204 :
    Nat :=
  ec41470_3400_1_32 ec41470_3400_1_1192

@[reducible] noncomputable def ec41470_3400_1_1205 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1_236 (ec41470_3400_1_1037 p) ec41470_3400_1_484

@[reducible] noncomputable def ec41470_3400_1_1206 :
    Nat :=
  ec41470_3400_1_32 ec41470_3400_1_1183

@[reducible] noncomputable def ec41470_3400_1_1207 :
    Nat :=
  ec41470_3400_1_1079 ec41470_3400_1_474

@[reducible] noncomputable def ec41470_3400_1_1208 :
    Nat :=
  ec41470_3400_1_1082 ec41470_3400_1_474

@[reducible] noncomputable def ec41470_3400_1_1209 :
    Nat :=
  ec41470_3400_1_1089 ec41470_3400_1_454

@[reducible] noncomputable def ec41470_3400_1_1211 :
    Nat :=
  ec41470_3400_1_1099 ec41470_3400_1_423

@[reducible] noncomputable def ec41470_3400_1_1212 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1_174 (ec41470_3400_1_1037 p) ec41470_3400_1_512

@[reducible] noncomputable def ec41470_3400_1_1213 :
    Nat :=
  ec41470_3400_1_1091 ec41470_3400_1_454

@[reducible] noncomputable def ec41470_3400_1_1214 :
    Nat :=
  ec41470_3400_1_1100 ec41470_3400_1_423

@[reducible] noncomputable def ec41470_3400_1_1215 :
    Nat :=
  Nat.mul (nat_lit 10000) ec41470_3400_1_1200

@[reducible] noncomputable def ec41470_3400_1_1216 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 90874012) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 90874012) ec41470_3400_1_164) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 90874012) ec41470_3400_1_164 (ec41470_3400_1_840 p) (ec41470_3400_1_848 p)

@[reducible] noncomputable def ec41470_3400_1_1217 :
    Nat :=
  ec41470_3400_1_1091 ec41470_3400_1_479

@[reducible] noncomputable def ec41470_3400_1_1218 :
    Nat :=
  ec41470_3400_1_1082 ec41470_3400_1_502

@[reducible] noncomputable def ec41470_3400_1_1219 :
    Nat :=
  Nat.add ec41470_3400_1_768 ec41470_3400_1_964

@[reducible] noncomputable def ec41470_3400_1_1220 :
    Nat :=
  Nat.add ec41470_3400_1_772 ec41470_3400_1_963

@[reducible] noncomputable def ec41470_3400_1_1221 :
    Nat :=
  ec41470_3400_1_1089 ec41470_3400_1_479

@[reducible] noncomputable def ec41470_3400_1_1223 :
    Nat :=
  ec41470_3400_1_1079 ec41470_3400_1_502

@[reducible] noncomputable def ec41470_3400_1_1224 :
    Nat :=
  ec41470_3400_1_1099 ec41470_3400_1_452

@[reducible] noncomputable def ec41470_3400_1_1225 :
    Nat :=
  ec41470_3400_1_1100 ec41470_3400_1_452

@[reducible] noncomputable def ec41470_3400_1_1226 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1_1212 p)

@[reducible] noncomputable def ec41470_3400_1_1227 :
    Nat :=
  ec41470_3400_1_1079 ec41470_3400_1_520

@[reducible] noncomputable def ec41470_3400_1_1228 :
    Nat :=
  ec41470_3400_1_1100 ec41470_3400_1_472

@[reducible] noncomputable def ec41470_3400_1_1229 :
    Nat :=
  ec41470_3400_1_1082 ec41470_3400_1_520

@[reducible] noncomputable def ec41470_3400_1_1230 :
    Nat :=
  ec41470_3400_1_1099 ec41470_3400_1_472

@[reducible] noncomputable def ec41470_3400_1_1231 :
    Nat :=
  ec41470_3400_1_1089 ec41470_3400_1_499

@[reducible] noncomputable def ec41470_3400_1_1232 :
    Nat :=
  ec41470_3400_1_1091 ec41470_3400_1_499

@[reducible] noncomputable def ec41470_3400_1_1233 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 28) (nat_lit 1) (ec41470_3400_1_1212 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 28))

@[reducible] noncomputable def ec41470_3400_1_1234 :
    Nat :=
  ec41470_3400_1_32 ec41470_3400_1_1220

@[reducible] noncomputable def ec41470_3400_1_1235 :
    Nat :=
  ec41470_3400_1_32 ec41470_3400_1_1219

@[reducible] noncomputable def ec41470_3400_1_1236 :
    Nat :=
  ec41470_3400_1_1099 ec41470_3400_1_507

@[reducible] noncomputable def ec41470_3400_1_1237 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → OAI.NumberTheory.ABC.Effective.Fold.Plan p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 976598022415821463316910285784542982988800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_300) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_300 ec41470_3400_1_503 (ec41470_3400_1_1039 p r)

@[reducible] noncomputable def ec41470_3400_1_1238 :
    Nat :=
  ec41470_3400_1_1089 ec41470_3400_1_529

@[reducible] noncomputable def ec41470_3400_1_1239 :
    Nat :=
  ec41470_3400_1_1091 ec41470_3400_1_529

@[reducible] noncomputable def ec41470_3400_1_1240 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → OAI.NumberTheory.ABC.Effective.Fold.Plan p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1953196044831649394388800184242807518080000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1953196044831649394388800184242807518080000) ec41470_3400_1_344) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1953196044831649394388800184242807518080000) ec41470_3400_1_344 ec41470_3400_1_503 (ec41470_3400_1_1038 p r)

@[reducible] noncomputable def ec41470_3400_1_1241 :
    Nat :=
  ec41470_3400_1_1082 ec41470_3400_1_551

@[reducible] noncomputable def ec41470_3400_1_1242 :
    Nat :=
  ec41470_3400_1_1079 ec41470_3400_1_551

@[reducible] noncomputable def ec41470_3400_1_1243 :
    Nat :=
  ec41470_3400_1_1100 ec41470_3400_1_507

@[reducible] noncomputable def ec41470_3400_1_1245 :
    Nat :=
  ec41470_3400_1_1082 ec41470_3400_1_593

@[reducible] noncomputable def ec41470_3400_1_1246 :
    Nat :=
  ec41470_3400_1_1091 ec41470_3400_1_552

@[reducible] noncomputable def ec41470_3400_1_1247 :
    Nat :=
  ec41470_3400_1_1089 ec41470_3400_1_552

@[reducible] noncomputable def ec41470_3400_1_1248 :
    Nat :=
  ec41470_3400_1_1079 ec41470_3400_1_593

@[reducible] noncomputable def ec41470_3400_1_1249 :
    Nat :=
  ec41470_3400_1_1099 ec41470_3400_1_517

@[reducible] noncomputable def ec41470_3400_1_1250 :
    Nat :=
  ec41470_3400_1_1100 ec41470_3400_1_517

@[reducible] noncomputable def ec41470_3400_1_1251 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → OAI.NumberTheory.ABC.Effective.Fold.Plan p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 90939804) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 90939804) ec41470_3400_1_305) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 90939804) ec41470_3400_1_305 (ec41470_3400_1_543 p) (ec41470_3400_1_1036 p r)

@[reducible] noncomputable def ec41470_3400_1_1252 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → OAI.NumberTheory.ABC.Effective.Fold.Plan p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 90886812) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 90886812) ec41470_3400_1_326) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 90886812) ec41470_3400_1_326 (ec41470_3400_1_543 p) (ec41470_3400_1_1033 p r)

@[reducible] noncomputable def ec41470_3400_1_1253 :
    Nat :=
  ec41470_3400_1_1079 ec41470_3400_1_608

@[reducible] noncomputable def ec41470_3400_1_1254 :
    Nat :=
  ec41470_3400_1_1100 ec41470_3400_1_558

@[reducible] noncomputable def ec41470_3400_1_1255 :
    Nat :=
  ec41470_3400_1_1089 ec41470_3400_1_578

@[reducible] noncomputable def ec41470_3400_1_1256 :
    Nat :=
  ec41470_3400_1_1091 ec41470_3400_1_578

@[reducible] noncomputable def ec41470_3400_1_1257 :
    Nat :=
  Nat.mul (nat_lit 3) ec41470_3400_1_1245

@[reducible] noncomputable def ec41470_3400_1_1258 :
    Nat :=
  ec41470_3400_1_1099 ec41470_3400_1_558

@[reducible] noncomputable def ec41470_3400_1_1259 :
    Nat :=
  Nat.mul (nat_lit 1) ec41470_3400_1_1245

@[reducible] noncomputable def ec41470_3400_1_1260 :
    Nat :=
  ec41470_3400_1_1082 ec41470_3400_1_608

@[reducible] noncomputable def ec41470_3400_1_1261 :
    Nat → Nat :=
  Nat.add ec41470_3400_1_1259

@[reducible] noncomputable def ec41470_3400_1_1262 :
    Nat :=
  Nat.mul (nat_lit 256) ec41470_3400_1_1253

@[reducible] noncomputable def ec41470_3400_1_1263 :
    Nat :=
  ec41470_3400_1_1091 ec41470_3400_1_618

@[reducible] noncomputable def ec41470_3400_1_1264 :
    Nat :=
  ec41470_3400_1_1079 ec41470_3400_1_649

@[reducible] noncomputable def ec41470_3400_1_1265 :
    Nat :=
  ec41470_3400_1_1089 ec41470_3400_1_618

@[reducible] noncomputable def ec41470_3400_1_1266 :
    Nat :=
  Nat.mul (nat_lit 3) ec41470_3400_1_1255

@[reducible] noncomputable def ec41470_3400_1_1267 :
    Nat :=
  Nat.add ec41470_3400_1_1010 ec41470_3400_1_782

@[reducible] noncomputable def ec41470_3400_1_1268 :
    Nat :=
  ec41470_3400_1_1082 ec41470_3400_1_649

@[reducible] noncomputable def ec41470_3400_1_1269 :
    Nat :=
  ec41470_3400_1_1099 ec41470_3400_1_597

@[reducible] noncomputable def ec41470_3400_1_1270 :
    Nat :=
  Nat.mul (nat_lit 1) ec41470_3400_1_1255

@[reducible] noncomputable def ec41470_3400_1_1271 :
    Nat :=
  ec41470_3400_1_1100 ec41470_3400_1_597

@[reducible] noncomputable def ec41470_3400_1_1273 :
    Nat :=
  ec41470_3400_1_1089 ec41470_3400_1_646

@[reducible] noncomputable def ec41470_3400_1_1274 :
    Nat :=
  ec41470_3400_1_1082 ec41470_3400_1_666

@[reducible] noncomputable def ec41470_3400_1_1275 :
    Nat :=
  Nat.mul (nat_lit 3) ec41470_3400_1_1271

@[reducible] noncomputable def ec41470_3400_1_1276 :
    Nat :=
  ec41470_3400_1_1100 ec41470_3400_1_619

@[reducible] noncomputable def ec41470_3400_1_1277 :
    Nat :=
  ec41470_3400_1_1091 ec41470_3400_1_646

@[reducible] noncomputable def ec41470_3400_1_1278 :
    Nat :=
  ec41470_3400_1_1099 ec41470_3400_1_619

@[reducible] noncomputable def ec41470_3400_1_1279 :
    Nat :=
  ec41470_3400_1_1079 ec41470_3400_1_666

@[reducible] noncomputable def ec41470_3400_1_1280 :
    Nat :=
  Nat.mul (nat_lit 1) ec41470_3400_1_1271

@[reducible] noncomputable def ec41470_3400_1_1281 :
    Nat :=
  ec41470_3400_1_23 ec41470_3400_1_1267

@[reducible] noncomputable def ec41470_3400_1_1282 :
    Nat :=
  ec41470_3400_1_1079 ec41470_3400_1_688

@[reducible] noncomputable def ec41470_3400_1_1283 :
    Nat :=
  ec41470_3400_1_1100 ec41470_3400_1_642

@[reducible] noncomputable def ec41470_3400_1_1284 :
    Nat :=
  ec41470_3400_1_1099 ec41470_3400_1_642

@[reducible] noncomputable def ec41470_3400_1_1285 :
    Nat :=
  ec41470_3400_1_1089 ec41470_3400_1_679

@[reducible] noncomputable def ec41470_3400_1_1286 :
    Nat :=
  ec41470_3400_1_1082 ec41470_3400_1_688

@[reducible] noncomputable def ec41470_3400_1_1287 :
    Nat :=
  ec41470_3400_1_1091 ec41470_3400_1_679

@[reducible] noncomputable def ec41470_3400_1_1288 :
    Nat :=
  ec41470_3400_1_1100 ec41470_3400_1_664

@[reducible] noncomputable def ec41470_3400_1_1289 :
    Nat :=
  ec41470_3400_1_1089 ec41470_3400_1_696

@[reducible] noncomputable def ec41470_3400_1_1290 :
    Nat :=
  ec41470_3400_1_1082 ec41470_3400_1_705

@[reducible] noncomputable def ec41470_3400_1_1291 :
    Nat :=
  ec41470_3400_1_1091 ec41470_3400_1_696

@[reducible] noncomputable def ec41470_3400_1_1292 :
    Nat :=
  ec41470_3400_1_1079 ec41470_3400_1_705

@[reducible] noncomputable def ec41470_3400_1_1293 :
    Nat :=
  ec41470_3400_1_1099 ec41470_3400_1_664

@[reducible] noncomputable def ec41470_3400_1_1294 :
    Nat :=
  ec41470_3400_1_1089 ec41470_3400_1_721

@[reducible] noncomputable def ec41470_3400_1_1295 :
    Nat :=
  ec41470_3400_1_1100 ec41470_3400_1_689

@[reducible] noncomputable def ec41470_3400_1_1296 :
    Nat :=
  ec41470_3400_1_1082 ec41470_3400_1_732

@[reducible] noncomputable def ec41470_3400_1_1297 :
    Nat :=
  ec41470_3400_1_1079 ec41470_3400_1_732

@[reducible] noncomputable def ec41470_3400_1_1298 :
    Nat :=
  ec41470_3400_1_1099 ec41470_3400_1_689

@[reducible] noncomputable def ec41470_3400_1_1299 :
    Nat :=
  ec41470_3400_1_1091 ec41470_3400_1_721

@[reducible] noncomputable def ec41470_3400_1_1300 :
    Nat :=
  Nat.mul (nat_lit 2) ec41470_3400_1_1293

@[reducible] noncomputable def ec41470_3400_1_1301 :
    Nat :=
  ec41470_3400_1_1099 ec41470_3400_1_712

@[reducible] noncomputable def ec41470_3400_1_1302 :
    Nat :=
  ec41470_3400_1_1100 ec41470_3400_1_712

@[reducible] noncomputable def ec41470_3400_1_1304 :
    Nat :=
  Nat.add ec41470_3400_1_1053 ec41470_3400_1_816

@[reducible] noncomputable def ec41470_3400_1_1305 :
    Nat :=
  ec41470_3400_1_1082 ec41470_3400_1_759

@[reducible] noncomputable def ec41470_3400_1_1306 :
    Nat :=
  Nat.add ec41470_3400_1_1049 ec41470_3400_1_822

@[reducible] noncomputable def ec41470_3400_1_1307 :
    Nat :=
  ec41470_3400_1_1091 ec41470_3400_1_733

@[reducible] noncomputable def ec41470_3400_1_1308 :
    Nat :=
  ec41470_3400_1_1089 ec41470_3400_1_733

@[reducible] noncomputable def ec41470_3400_1_1309 :
    Nat :=
  ec41470_3400_1_1079 ec41470_3400_1_759

@[reducible] noncomputable def ec41470_3400_1_1311 :
    Nat :=
  ec41470_3400_1_1082 ec41470_3400_1_779

@[reducible] noncomputable def ec41470_3400_1_1312 :
    Nat :=
  ec41470_3400_1_1089 ec41470_3400_1_773

@[reducible] noncomputable def ec41470_3400_1_1313 :
    Nat :=
  ec41470_3400_1_1091 ec41470_3400_1_773

@[reducible] noncomputable def ec41470_3400_1_1314 :
    Nat :=
  ec41470_3400_1_1099 ec41470_3400_1_734

@[reducible] noncomputable def ec41470_3400_1_1315 :
    Nat :=
  ec41470_3400_1_1100 ec41470_3400_1_734

@[reducible] noncomputable def ec41470_3400_1_1316 :
    Nat :=
  ec41470_3400_1_1079 ec41470_3400_1_779

@[reducible] noncomputable def ec41470_3400_1_1317 :
    Nat :=
  ec41470_3400_1_23 ec41470_3400_1_1306

@[reducible] noncomputable def ec41470_3400_1_1318 :
    Nat :=
  ec41470_3400_1_23 ec41470_3400_1_1304

@[reducible] noncomputable def ec41470_3400_1_1319 :
    Nat :=
  ec41470_3400_1_1091 ec41470_3400_1_780

@[reducible] noncomputable def ec41470_3400_1_1320 :
    Nat :=
  ec41470_3400_1_1079 ec41470_3400_1_795

@[reducible] noncomputable def ec41470_3400_1_1321 :
    Nat :=
  ec41470_3400_1_1089 ec41470_3400_1_780

@[reducible] noncomputable def ec41470_3400_1_1322 :
    Nat :=
  ec41470_3400_1_1082 ec41470_3400_1_795

@[reducible] noncomputable def ec41470_3400_1_1323 :
    Nat :=
  ec41470_3400_1_1099 ec41470_3400_1_764

@[reducible] noncomputable def ec41470_3400_1_1324 :
    Nat :=
  ec41470_3400_1_1100 ec41470_3400_1_764

@[reducible] noncomputable def ec41470_3400_1_1325 :
    Nat :=
  ec41470_3400_1_1079 ec41470_3400_1_821

@[reducible] noncomputable def ec41470_3400_1_1326 :
    Nat :=
  ec41470_3400_1_1091 ec41470_3400_1_799

@[reducible] noncomputable def ec41470_3400_1_1327 :
    Nat :=
  ec41470_3400_1_1082 ec41470_3400_1_821

@[reducible] noncomputable def ec41470_3400_1_1328 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → OAI.NumberTheory.ABC.Effective.Fold.Plan p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 976598022415821463316910285784542982988800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_390) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_390 (ec41470_3400_1_188 p) (ec41470_3400_1_1237 p r)

@[reducible] noncomputable def ec41470_3400_1_1329 :
    Nat :=
  ec41470_3400_1_1099 ec41470_3400_1_783

@[reducible] noncomputable def ec41470_3400_1_1330 :
    Nat :=
  ec41470_3400_1_1100 ec41470_3400_1_783

@[reducible] noncomputable def ec41470_3400_1_1331 :
    Nat :=
  ec41470_3400_1_1089 ec41470_3400_1_799

@[reducible] noncomputable def ec41470_3400_1_1332 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → OAI.NumberTheory.ABC.Effective.Fold.Plan p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1953196044831649394388800184242807518080000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1953196044831649394388800184242807518080000) ec41470_3400_1_373) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1953196044831649394388800184242807518080000) ec41470_3400_1_373 (ec41470_3400_1_188 p) (ec41470_3400_1_1240 p r)

@[reducible] noncomputable def ec41470_3400_1_1333 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → OAI.NumberTheory.ABC.Effective.Fold.Plan p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 19403257560140390905493542400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19403257560140390905493542400) ec41470_3400_1_388) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 19403257560140390905493542400) ec41470_3400_1_388 (ec41470_3400_1_544 p) (ec41470_3400_1_1148 p r)

@[reducible] noncomputable def ec41470_3400_1_1334 :
    Nat :=
  ec41470_3400_1_1082 ec41470_3400_1_836

@[reducible] noncomputable def ec41470_3400_1_1335 :
    Nat :=
  ec41470_3400_1_1099 ec41470_3400_1_797

@[reducible] noncomputable def ec41470_3400_1_1336 :
    Nat :=
  ec41470_3400_1_1079 ec41470_3400_1_836

@[reducible] noncomputable def ec41470_3400_1_1337 :
    Nat :=
  ec41470_3400_1_1100 ec41470_3400_1_797

@[reducible] noncomputable def ec41470_3400_1_1338 :
    Nat :=
  ec41470_3400_1_1089 ec41470_3400_1_819

@[reducible] noncomputable def ec41470_3400_1_1339 :
    Nat :=
  ec41470_3400_1_1091 ec41470_3400_1_819

@[reducible] noncomputable def ec41470_3400_1_1340 :
    Nat :=
  ec41470_3400_1_1091 ec41470_3400_1_831

@[reducible] noncomputable def ec41470_3400_1_1341 :
    Nat :=
  ec41470_3400_1_1099 ec41470_3400_1_824

@[reducible] noncomputable def ec41470_3400_1_1342 :
    Nat :=
  ec41470_3400_1_1082 ec41470_3400_1_847

@[reducible] noncomputable def ec41470_3400_1_1343 :
    Nat :=
  ec41470_3400_1_1100 ec41470_3400_1_824

@[reducible] noncomputable def ec41470_3400_1_1344 :
    Nat :=
  Nat.add ec41470_3400_1_974 ec41470_3400_1_957

@[reducible] noncomputable def ec41470_3400_1_1345 :
    Nat :=
  ec41470_3400_1_1079 ec41470_3400_1_847

@[reducible] noncomputable def ec41470_3400_1_1346 :
    Nat :=
  ec41470_3400_1_1089 ec41470_3400_1_831

@[reducible] noncomputable def ec41470_3400_1_1347 :
    Nat :=
  ec41470_3400_1_1082 ec41470_3400_1_853

@[reducible] noncomputable def ec41470_3400_1_1348 :
    Nat :=
  ec41470_3400_1_1100 ec41470_3400_1_839

@[reducible] noncomputable def ec41470_3400_1_1349 :
    Nat :=
  ec41470_3400_1_1079 ec41470_3400_1_853

@[reducible] noncomputable def ec41470_3400_1_1350 :
    Nat :=
  ec41470_3400_1_1089 ec41470_3400_1_841

@[reducible] noncomputable def ec41470_3400_1_1351 :
    Nat :=
  ec41470_3400_1_1091 ec41470_3400_1_841

@[reducible] noncomputable def ec41470_3400_1_1352 :
    Nat :=
  ec41470_3400_1_1099 ec41470_3400_1_839

@[reducible] noncomputable def ec41470_3400_1_1353 :
    Nat :=
  ec41470_3400_1_1079 ec41470_3400_1_866

@[reducible] noncomputable def ec41470_3400_1_1354 :
    Nat :=
  ec41470_3400_1_1091 ec41470_3400_1_854

@[reducible] noncomputable def ec41470_3400_1_1355 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 90874012) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 90874012) ec41470_3400_1_273) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 90874012) ec41470_3400_1_273 (ec41470_3400_1_543 p) (ec41470_3400_1_1216 p)

@[reducible] noncomputable def ec41470_3400_1_1356 :
    Nat :=
  ec41470_3400_1_1099 ec41470_3400_1_843

@[reducible] noncomputable def ec41470_3400_1_1357 :
    Nat :=
  ec41470_3400_1_1100 ec41470_3400_1_843

@[reducible] noncomputable def ec41470_3400_1_1358 :
    Nat :=
  ec41470_3400_1_1089 ec41470_3400_1_854

@[reducible] noncomputable def ec41470_3400_1_1359 :
    Nat :=
  ec41470_3400_1_1082 ec41470_3400_1_895

@[reducible] noncomputable def ec41470_3400_1_1360 :
    Nat :=
  ec41470_3400_1_1100 ec41470_3400_1_852

@[reducible] noncomputable def ec41470_3400_1_1361 :
    Nat :=
  ec41470_3400_1_1079 ec41470_3400_1_895

@[reducible] noncomputable def ec41470_3400_1_1362 :
    Nat :=
  ec41470_3400_1_1089 ec41470_3400_1_865

@[reducible] noncomputable def ec41470_3400_1_1363 :
    Nat :=
  ec41470_3400_1_1091 ec41470_3400_1_865

@[reducible] noncomputable def ec41470_3400_1_1364 :
    Nat :=
  ec41470_3400_1_1099 ec41470_3400_1_852

@[reducible] noncomputable def ec41470_3400_1_1365 :
    Nat :=
  ec41470_3400_1_1079 ec41470_3400_1_909

@[reducible] noncomputable def ec41470_3400_1_1366 :
    Nat :=
  ec41470_3400_1_1082 ec41470_3400_1_909

@[reducible] noncomputable def ec41470_3400_1_1367 :
    Nat :=
  ec41470_3400_1_1091 ec41470_3400_1_894

@[reducible] noncomputable def ec41470_3400_1_1368 :
    Nat :=
  ec41470_3400_1_1089 ec41470_3400_1_894

@[reducible] noncomputable def ec41470_3400_1_1369 :
    Nat :=
  ec41470_3400_1_1100 ec41470_3400_1_868

@[reducible] noncomputable def ec41470_3400_1_1370 :
    Nat :=
  ec41470_3400_1_1099 ec41470_3400_1_868

@[reducible] noncomputable def ec41470_3400_1_1371 :
    Nat :=
  ec41470_3400_1_1100 ec41470_3400_1_901

@[reducible] noncomputable def ec41470_3400_1_1372 :
    Nat :=
  ec41470_3400_1_1099 ec41470_3400_1_901

@[reducible] noncomputable def ec41470_3400_1_1373 :
    Nat :=
  ec41470_3400_1_1089 ec41470_3400_1_912

@[reducible] noncomputable def ec41470_3400_1_1374 :
    Nat :=
  ec41470_3400_1_1082 ec41470_3400_1_919

@[reducible] noncomputable def ec41470_3400_1_1375 :
    Nat :=
  ec41470_3400_1_1079 ec41470_3400_1_919

@[reducible] noncomputable def ec41470_3400_1_1376 :
    Nat :=
  ec41470_3400_1_1091 ec41470_3400_1_912

@[reducible] noncomputable def ec41470_3400_1_1378 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → OAI.NumberTheory.ABC.Effective.Fold.Plan p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 90886812) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 90886812) ec41470_3400_1_368) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 90886812) ec41470_3400_1_368 ec41470_3400_1_503 (ec41470_3400_1_1252 p r)

@[reducible] noncomputable def ec41470_3400_1_1379 :
    Nat :=
  ec41470_3400_1_1089 ec41470_3400_1_918

@[reducible] noncomputable def ec41470_3400_1_1380 :
    Nat :=
  ec41470_3400_1_1079 ec41470_3400_1_925

@[reducible] noncomputable def ec41470_3400_1_1381 :
    Nat :=
  ec41470_3400_1_1091 ec41470_3400_1_918

@[reducible] noncomputable def ec41470_3400_1_1382 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → OAI.NumberTheory.ABC.Effective.Fold.Plan p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 90939804) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 90939804) ec41470_3400_1_363) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 90939804) ec41470_3400_1_363 ec41470_3400_1_503 (ec41470_3400_1_1251 p r)

@[reducible] noncomputable def ec41470_3400_1_1383 :
    Nat :=
  ec41470_3400_1_1099 ec41470_3400_1_914

@[reducible] noncomputable def ec41470_3400_1_1384 :
    Nat :=
  ec41470_3400_1_1082 ec41470_3400_1_925

@[reducible] noncomputable def ec41470_3400_1_1386 :
    Nat :=
  ec41470_3400_1_1100 ec41470_3400_1_914

@[reducible] noncomputable def ec41470_3400_1_1387 :
    Nat :=
  Nat.add ec41470_3400_1_1016 ec41470_3400_1_988

@[reducible] noncomputable def ec41470_3400_1_1388 :
    Nat :=
  Nat.mul (nat_lit 1000) ec41470_3400_1_1376

@[reducible] noncomputable def ec41470_3400_1_1389 :
    Nat :=
  Nat.add ec41470_3400_1_1020 ec41470_3400_1_987

@[reducible] noncomputable def ec41470_3400_1_1390 :
    Nat :=
  Nat.mul (nat_lit 100) ec41470_3400_1_1373

@[reducible] noncomputable def ec41470_3400_1_1391 :
    Nat :=
  ec41470_3400_1_1091 ec41470_3400_1_928

@[reducible] noncomputable def ec41470_3400_1_1392 :
    Nat :=
  ec41470_3400_1_1089 ec41470_3400_1_928

@[reducible] noncomputable def ec41470_3400_1_1393 :
    Nat :=
  ec41470_3400_1_1079 ec41470_3400_1_944

@[reducible] noncomputable def ec41470_3400_1_1394 :
    Nat :=
  ec41470_3400_1_1100 ec41470_3400_1_917

@[reducible] noncomputable def ec41470_3400_1_1395 :
    Nat :=
  ec41470_3400_1_1082 ec41470_3400_1_944

@[reducible] noncomputable def ec41470_3400_1_1396 :
    Nat :=
  ec41470_3400_1_1099 ec41470_3400_1_917

@[reducible] noncomputable def ec41470_3400_1_1399 :
    Nat :=
  ec41470_3400_1_1089 ec41470_3400_1_945

@[reducible] noncomputable def ec41470_3400_1_1400 :
    Nat :=
  ec41470_3400_1_1082 ec41470_3400_1_951

@[reducible] noncomputable def ec41470_3400_1_1401 :
    Nat :=
  ec41470_3400_1_1079 ec41470_3400_1_951

@[reducible] noncomputable def ec41470_3400_1_1402 :
    Nat :=
  ec41470_3400_1_1100 ec41470_3400_1_923

@[reducible] noncomputable def ec41470_3400_1_1403 :
    Nat :=
  ec41470_3400_1_1099 ec41470_3400_1_923

@[reducible] noncomputable def ec41470_3400_1_1404 :
    Nat :=
  ec41470_3400_1_1091 ec41470_3400_1_945

@[reducible] noncomputable def ec41470_3400_1_1405 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → OAI.NumberTheory.ABC.Effective.Fold.Plan p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 19403257560140390905493542400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19403257560140390905493542400) ec41470_3400_1_415) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 19403257560140390905493542400) ec41470_3400_1_415 ec41470_3400_1_64 (ec41470_3400_1_1333 p r)

@[reducible] noncomputable def ec41470_3400_1_1406 :
    Nat :=
  Nat.mul (nat_lit 100) ec41470_3400_1_1402

@[reducible] noncomputable def ec41470_3400_1_1407 :
    Nat :=
  Nat.mul (nat_lit 1000) ec41470_3400_1_1403

@[reducible] noncomputable def ec41470_3400_1_1408 :
    Nat :=
  ec41470_3400_1_1089 ec41470_3400_1_949

@[reducible] noncomputable def ec41470_3400_1_1409 :
    Nat :=
  ec41470_3400_1_1091 ec41470_3400_1_949

@[reducible] noncomputable def ec41470_3400_1_1410 :
    Nat :=
  ec41470_3400_1_1099 ec41470_3400_1_946

@[reducible] noncomputable def ec41470_3400_1_1411 :
    Nat :=
  ec41470_3400_1_1079 ec41470_3400_1_962

@[reducible] noncomputable def ec41470_3400_1_1412 :
    Nat :=
  ec41470_3400_1_1100 ec41470_3400_1_946

@[reducible] noncomputable def ec41470_3400_1_1413 :
    Nat :=
  ec41470_3400_1_1082 ec41470_3400_1_962

@[reducible] noncomputable def ec41470_3400_1_1417 :
    Nat :=
  ec41470_3400_1_1082 ec41470_3400_1_970

@[reducible] noncomputable def ec41470_3400_1_1418 :
    Nat :=
  Nat.mul (nat_lit 65536) ec41470_3400_1_1411

@[reducible] noncomputable def ec41470_3400_1_1419 :
    Nat :=
  ec41470_3400_1_1079 ec41470_3400_1_970

@[reducible] noncomputable def ec41470_3400_1_1420 :
    Nat :=
  ec41470_3400_1_1091 ec41470_3400_1_959

@[reducible] noncomputable def ec41470_3400_1_1421 :
    Nat :=
  ec41470_3400_1_1099 ec41470_3400_1_952

@[reducible] noncomputable def ec41470_3400_1_1422 :
    Nat :=
  ec41470_3400_1_1089 ec41470_3400_1_959

@[reducible] noncomputable def ec41470_3400_1_1423 :
    Nat :=
  ec41470_3400_1_1100 ec41470_3400_1_952

@[reducible] noncomputable def ec41470_3400_1_1424 :
    Nat :=
  ec41470_3400_1_1099 ec41470_3400_1_960

@[reducible] noncomputable def ec41470_3400_1_1425 :
    Nat :=
  ec41470_3400_1_1091 ec41470_3400_1_973

@[reducible] noncomputable def ec41470_3400_1_1426 :
    Nat :=
  Nat.mul (nat_lit 214) ec41470_3400_1_1419

@[reducible] noncomputable def ec41470_3400_1_1427 :
    Nat :=
  ec41470_3400_1_1100 ec41470_3400_1_960

@[reducible] noncomputable def ec41470_3400_1_1428 :
    Nat :=
  ec41470_3400_1_1089 ec41470_3400_1_973

@[reducible] noncomputable def ec41470_3400_1_1429 :
    Nat :=
  ec41470_3400_1_1082 ec41470_3400_1_982

@[reducible] noncomputable def ec41470_3400_1_1430 :
    Nat :=
  Nat.mul (nat_lit 3) ec41470_3400_1_1417

@[reducible] noncomputable def ec41470_3400_1_1431 :
    Nat :=
  ec41470_3400_1_1079 ec41470_3400_1_982

@[reducible] noncomputable def ec41470_3400_1_1432 :
    Nat :=
  ec41470_3400_1_1099 ec41470_3400_1_967

@[reducible] noncomputable def ec41470_3400_1_1433 :
    Nat :=
  ec41470_3400_1_1100 ec41470_3400_1_967

@[reducible] noncomputable def ec41470_3400_1_1434 :
    Nat :=
  ec41470_3400_1_1079 ec41470_3400_1_998

@[reducible] noncomputable def ec41470_3400_1_1435 :
    Nat :=
  ec41470_3400_1_1082 ec41470_3400_1_998

@[reducible] noncomputable def ec41470_3400_1_1436 :
    Nat :=
  ec41470_3400_1_1089 ec41470_3400_1_980

@[reducible] noncomputable def ec41470_3400_1_1437 :
    Nat :=
  ec41470_3400_1_1091 ec41470_3400_1_980

@[reducible] noncomputable def ec41470_3400_1_1438 :
    Nat :=
  ec41470_3400_1_1079 ec41470_3400_1_1006

@[reducible] noncomputable def ec41470_3400_1_1439 :
    Nat :=
  ec41470_3400_1_1082 ec41470_3400_1_1006

@[reducible] noncomputable def ec41470_3400_1_1440 :
    Nat :=
  Nat.mul (nat_lit 65536) ec41470_3400_1_1437

@[reducible] noncomputable def ec41470_3400_1_1442 :
    Nat :=
  ec41470_3400_1_1099 ec41470_3400_1_978

@[reducible] noncomputable def ec41470_3400_1_1443 :
    Nat :=
  ec41470_3400_1_1091 ec41470_3400_1_993

@[reducible] noncomputable def ec41470_3400_1_1444 :
    Nat :=
  ec41470_3400_1_1100 ec41470_3400_1_978

@[reducible] noncomputable def ec41470_3400_1_1445 :
    Nat :=
  ec41470_3400_1_1089 ec41470_3400_1_993

@[reducible] noncomputable def ec41470_3400_1_1447 :
    Nat :=
  ec41470_3400_1_1099 ec41470_3400_1_994

@[reducible] noncomputable def ec41470_3400_1_1448 :
    Nat :=
  ec41470_3400_1_1079 ec41470_3400_1_1028

@[reducible] noncomputable def ec41470_3400_1_1449 :
    Nat :=
  ec41470_3400_1_1100 ec41470_3400_1_994

@[reducible] noncomputable def ec41470_3400_1_1450 :
    Nat :=
  ec41470_3400_1_1089 ec41470_3400_1_1007

@[reducible] noncomputable def ec41470_3400_1_1451 :
    Nat :=
  ec41470_3400_1_1091 ec41470_3400_1_1007

@[reducible] noncomputable def ec41470_3400_1_1452 :
    Nat :=
  ec41470_3400_1_1082 ec41470_3400_1_1028

@[reducible] noncomputable def ec41470_3400_1_1453 :
    Nat :=
  ec41470_3400_1_1091 ec41470_3400_1_1027

@[reducible] noncomputable def ec41470_3400_1_1454 :
    Nat :=
  ec41470_3400_1_1089 ec41470_3400_1_1027

@[reducible] noncomputable def ec41470_3400_1_1455 :
    Nat :=
  Nat.mul (nat_lit 214) ec41470_3400_1_1451

@[reducible] noncomputable def ec41470_3400_1_1456 :
    Nat :=
  ec41470_3400_1_1079 ec41470_3400_1_1043

@[reducible] noncomputable def ec41470_3400_1_1457 :
    Nat :=
  ec41470_3400_1_1100 ec41470_3400_1_1008

@[reducible] noncomputable def ec41470_3400_1_1458 :
    Nat :=
  Nat.mul (nat_lit 3) ec41470_3400_1_1450

@[reducible] noncomputable def ec41470_3400_1_1459 :
    Nat :=
  ec41470_3400_1_1082 ec41470_3400_1_1043

@[reducible] noncomputable def ec41470_3400_1_1460 :
    Nat :=
  ec41470_3400_1_1099 ec41470_3400_1_1008

@[reducible] noncomputable def ec41470_3400_1_1461 :
    Nat :=
  ec41470_3400_1_1079 ec41470_3400_1_1051

@[reducible] noncomputable def ec41470_3400_1_1462 :
    Nat :=
  ec41470_3400_1_1082 ec41470_3400_1_1051

@[reducible] noncomputable def ec41470_3400_1_1463 :
    Nat :=
  ec41470_3400_1_1100 ec41470_3400_1_1026

@[reducible] noncomputable def ec41470_3400_1_1464 :
    Nat :=
  ec41470_3400_1_1099 ec41470_3400_1_1026

@[reducible] noncomputable def ec41470_3400_1_1465 :
    Nat :=
  Nat.mul (nat_lit 65536) ec41470_3400_1_1460

@[reducible] noncomputable def ec41470_3400_1_1466 :
    Nat :=
  ec41470_3400_1_1089 ec41470_3400_1_1040

@[reducible] noncomputable def ec41470_3400_1_1467 :
    Nat :=
  ec41470_3400_1_1091 ec41470_3400_1_1040

@[reducible] noncomputable def ec41470_3400_1_1468 :
    Nat :=
  Nat.mul (nat_lit 3) ec41470_3400_1_1463

@[reducible] noncomputable def ec41470_3400_1_1469 :
    Nat :=
  ec41470_3400_1_1082 ec41470_3400_1_1057

@[reducible] noncomputable def ec41470_3400_1_1470 :
    Nat :=
  ec41470_3400_1_1100 ec41470_3400_1_1041

@[reducible] noncomputable def ec41470_3400_1_1471 :
    Nat :=
  ec41470_3400_1_1099 ec41470_3400_1_1041

@[reducible] noncomputable def ec41470_3400_1_1472 :
    Nat :=
  ec41470_3400_1_1091 ec41470_3400_1_1048

@[reducible] noncomputable def ec41470_3400_1_1473 :
    Nat :=
  ec41470_3400_1_1079 ec41470_3400_1_1057

@[reducible] noncomputable def ec41470_3400_1_1474 :
    Nat :=
  Nat.mul (nat_lit 214) ec41470_3400_1_1464

@[reducible] noncomputable def ec41470_3400_1_1475 :
    Nat :=
  ec41470_3400_1_1089 ec41470_3400_1_1048

@[reducible] noncomputable def ec41470_3400_1_1476 :
    Nat :=
  ec41470_3400_1_1089 ec41470_3400_1_1061

@[reducible] noncomputable def ec41470_3400_1_1477 :
    Nat :=
  ec41470_3400_1_1100 ec41470_3400_1_1052

@[reducible] noncomputable def ec41470_3400_1_1478 :
    Nat :=
  ec41470_3400_1_1082 ec41470_3400_1_1067

@[reducible] noncomputable def ec41470_3400_1_1479 :
    Nat :=
  ec41470_3400_1_1091 ec41470_3400_1_1061

@[reducible] noncomputable def ec41470_3400_1_1480 :
    Nat :=
  ec41470_3400_1_1099 ec41470_3400_1_1052

@[reducible] noncomputable def ec41470_3400_1_1481 :
    Nat :=
  ec41470_3400_1_1079 ec41470_3400_1_1067

@[reducible] noncomputable def ec41470_3400_1_1483 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → OAI.NumberTheory.ABC.Effective.Fold.Plan p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1953196044831649394388800184242807518080000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1953196044831649394388800184242807518080000) ec41470_3400_1_423) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1953196044831649394388800184242807518080000) ec41470_3400_1_423 (ec41470_3400_1_544 p) (ec41470_3400_1_1332 p r)

@[reducible] noncomputable def ec41470_3400_1_1484 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → OAI.NumberTheory.ABC.Effective.Fold.Plan p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 976598022415821463316910285784542982988800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_425) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_425 (ec41470_3400_1_544 p) (ec41470_3400_1_1328 p r)

@[reducible] noncomputable def ec41470_3400_1_1486 :
    Nat :=
  ec41470_3400_1_1100 ec41470_3400_1_1056

@[reducible] noncomputable def ec41470_3400_1_1487 :
    Nat :=
  ec41470_3400_1_1091 ec41470_3400_1_1065

@[reducible] noncomputable def ec41470_3400_1_1488 :
    Nat :=
  ec41470_3400_1_1089 ec41470_3400_1_1065

@[reducible] noncomputable def ec41470_3400_1_1489 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 90874012) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 90874012) ec41470_3400_1_315) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 90874012) ec41470_3400_1_315 ec41470_3400_1_503 (ec41470_3400_1_1355 p)

@[reducible] noncomputable def ec41470_3400_1_1490 :
    Nat :=
  ec41470_3400_1_1099 ec41470_3400_1_1056

@[reducible] noncomputable def ec41470_3400_1_1491 :
    Nat :=
  Nat.add ec41470_3400_1_1032 ec41470_3400_1_1155

@[reducible] noncomputable def ec41470_3400_1_1492 :
    Nat :=
  ec41470_3400_1_1100 ec41470_3400_1_1066

@[reducible] noncomputable def ec41470_3400_1_1493 :
    Nat :=
  ec41470_3400_1_1099 ec41470_3400_1_1066

@[reducible] noncomputable def ec41470_3400_1_1494 :
    Nat :=
  ec41470_3400_1_1091 ec41470_3400_1_1075

@[reducible] noncomputable def ec41470_3400_1_1495 :
    Nat :=
  ec41470_3400_1_1089 ec41470_3400_1_1075

@[reducible] noncomputable def ec41470_3400_1_1496 :
    Nat :=
  Nat.add ec41470_3400_1_1080 ec41470_3400_1_1088

@[reducible] noncomputable def ec41470_3400_1_1497 :
    Nat :=
  Nat.add ec41470_3400_1_1081 ec41470_3400_1_1090

@[reducible] noncomputable def ec41470_3400_1_1498 :
    Nat :=
  ec41470_3400_1_1099 ec41470_3400_1_1074

@[reducible] noncomputable def ec41470_3400_1_1499 :
    Nat :=
  ec41470_3400_1_1100 ec41470_3400_1_1074

@[reducible] noncomputable def ec41470_3400_1_1501 :
    Nat :=
  ec41470_3400_1_1100 ec41470_3400_1_1085

@[reducible] noncomputable def ec41470_3400_1_1502 :
    Nat :=
  ec41470_3400_1_1099 ec41470_3400_1_1085

@[reducible] noncomputable def ec41470_3400_1_1503 :
    Nat :=
  Nat.add ec41470_3400_1_1025 ec41470_3400_1_1194

@[reducible] noncomputable def ec41470_3400_1_1504 :
    Nat :=
  Nat.add ec41470_3400_1_1023 ec41470_3400_1_1202

@[reducible] noncomputable def ec41470_3400_1_1505 :
    Nat :=
  Nat.add ec41470_3400_1_1168 ec41470_3400_1_1108

@[reducible] noncomputable def ec41470_3400_1_1506 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 90874012) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 90874012) ec41470_3400_1_389) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 90874012) ec41470_3400_1_389 ec41470_3400_1_67 (ec41470_3400_1_1489 p)

@[reducible] noncomputable def ec41470_3400_1_1507 :
    Nat :=
  Nat.add ec41470_3400_1_1146 ec41470_3400_1_1157

@[reducible] noncomputable def ec41470_3400_1_1508 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) ec41470_3400_1_42) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 28) ec41470_3400_1_42 (ec41470_3400_1_1044 p) (ec41470_3400_1_1233 p)

@[reducible] noncomputable def ec41470_3400_1_1509 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 8686687)) ec41470_3400_1_1505

@[reducible] noncomputable def ec41470_3400_1_1510 :
    Nat :=
  Nat.add ec41470_3400_1_1153 ec41470_3400_1_1160

@[reducible] noncomputable def ec41470_3400_1_1511 :
    Nat :=
  Nat.add ec41470_3400_1_1185 ec41470_3400_1_1134

@[reducible] noncomputable def ec41470_3400_1_1512 :
    Nat :=
  ec41470_3400_1_15 ec41470_3400_1_1510

@[reducible] noncomputable def ec41470_3400_1_1513 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 1477853183)) ec41470_3400_1_1511

@[reducible] noncomputable def ec41470_3400_1_1517 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 28) ec41470_3400_1_79 (ec41470_3400_1_1508 p)

@[reducible] noncomputable def ec41470_3400_1_1518 :
    Nat :=
  Nat.add ec41470_3400_1_1165 ec41470_3400_1_1191

@[reducible] noncomputable def ec41470_3400_1_1524 :
    Nat :=
  Nat.add ec41470_3400_1_1199 ec41470_3400_1_1164

@[reducible] noncomputable def ec41470_3400_1_1525 :
    Nat :=
  Nat.add ec41470_3400_1_1203 ec41470_3400_1_1172

@[reducible] noncomputable def ec41470_3400_1_1526 :
    Nat :=
  ec41470_3400_1_10 ec41470_3400_1_1518

@[reducible] noncomputable def ec41470_3400_1_1527 :
    Nat :=
  Nat.add ec41470_3400_1_1177 ec41470_3400_1_1195

@[reducible] noncomputable def ec41470_3400_1_1529 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 2955706367)) ec41470_3400_1_1524

@[reducible] noncomputable def ec41470_3400_1_1530 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 1323537121935359999)) ec41470_3400_1_1525

@[reducible] noncomputable def ec41470_3400_1_1531 :
    Nat :=
  Nat.add ec41470_3400_1_1215 ec41470_3400_1_1175

@[reducible] noncomputable def ec41470_3400_1_1532 :
    Nat :=
  Nat.add ec41470_3400_1_1281 ec41470_3400_1_1070

@[reducible] noncomputable def ec41470_3400_1_1533 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 175308799)) ec41470_3400_1_1527

@[reducible] noncomputable def ec41470_3400_1_1534 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 2647074243870719999)) ec41470_3400_1_1531

@[reducible] noncomputable def ec41470_3400_1_1535 :
    Nat :=
  Nat.add ec41470_3400_1_1248 ec41470_3400_1_1149

@[reducible] noncomputable def ec41470_3400_1_1536 :
    Nat :=
  ec41470_3400_1_1261 ec41470_3400_1_1138

@[reducible] noncomputable def ec41470_3400_1_1537 :
    Nat :=
  Nat.add ec41470_3400_1_1176 ec41470_3400_1_1242

@[reducible] noncomputable def ec41470_3400_1_1538 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → OAI.NumberTheory.ABC.Effective.Fold.Plan p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 90939804) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 90939804) ec41470_3400_1_420) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 90939804) ec41470_3400_1_420 (ec41470_3400_1_840 p) (ec41470_3400_1_1382 p r)

@[reducible] noncomputable def ec41470_3400_1_1540 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → OAI.NumberTheory.ABC.Effective.Fold.Plan p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 90886812) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 90886812) ec41470_3400_1_414) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 90886812) ec41470_3400_1_414 (ec41470_3400_1_840 p) (ec41470_3400_1_1378 p r)

@[reducible] noncomputable def ec41470_3400_1_1541 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 525926399)) ec41470_3400_1_1535

@[reducible] noncomputable def ec41470_3400_1_1542 :
    Nat :=
  Nat.add ec41470_3400_1_1019 ec41470_3400_1_1344

@[reducible] noncomputable def ec41470_3400_1_1543 :
    Nat :=
  Nat.add ec41470_3400_1_1270 ec41470_3400_1_1152

@[reducible] noncomputable def ec41470_3400_1_1544 :
    Nat :=
  Nat.add ec41470_3400_1_1104 ec41470_3400_1_1286

@[reducible] noncomputable def ec41470_3400_1_1545 :
    Nat :=
  Nat.add ec41470_3400_1_1286 ec41470_3400_1_1110

@[reducible] noncomputable def ec41470_3400_1_1546 :
    Nat :=
  Nat.add ec41470_3400_1_1207 ec41470_3400_1_1223

@[reducible] noncomputable def ec41470_3400_1_1547 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 90874012) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 90874012) ec41470_3400_1_421) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 90874012) ec41470_3400_1_421 (ec41470_3400_1_180 p) (ec41470_3400_1_1506 p)

@[reducible] noncomputable def ec41470_3400_1_1548 :
    Nat :=
  Nat.add ec41470_3400_1_1111 ec41470_3400_1_1290

@[reducible] noncomputable def ec41470_3400_1_1549 :
    Nat :=
  Nat.add ec41470_3400_1_1262 ec41470_3400_1_1170

@[reducible] noncomputable def ec41470_3400_1_1550 :
    Nat :=
  Nat.add ec41470_3400_1_1136 ec41470_3400_1_1285

@[reducible] noncomputable def ec41470_3400_1_1551 :
    Nat :=
  Nat.add ec41470_3400_1_1234 ec41470_3400_1_1206

@[reducible] noncomputable def ec41470_3400_1_1552 :
    Nat :=
  Nat.add ec41470_3400_1_1256 ec41470_3400_1_1180

@[reducible] noncomputable def ec41470_3400_1_1553 :
    Nat :=
  Nat.add ec41470_3400_1_1285 ec41470_3400_1_1128

@[reducible] noncomputable def ec41470_3400_1_1554 :
    Nat :=
  Nat.add ec41470_3400_1_1235 ec41470_3400_1_1204

@[reducible] noncomputable def ec41470_3400_1_1555 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 262963174)) ec41470_3400_1_1544

@[reducible] noncomputable def ec41470_3400_1_1556 :
    Nat :=
  Nat.add ec41470_3400_1_1280 ec41470_3400_1_1161

@[reducible] noncomputable def ec41470_3400_1_1557 :
    Nat :=
  Nat.add ec41470_3400_1_1196 ec41470_3400_1_1246

@[reducible] noncomputable def ec41470_3400_1_1558 :
    Nat :=
  Nat.add ec41470_3400_1_1217 ec41470_3400_1_1232

@[reducible] noncomputable def ec41470_3400_1_1559 :
    Nat :=
  ec41470_3400_1_7 ec41470_3400_1_1550

@[reducible] noncomputable def ec41470_3400_1_1560 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 112197631999)) ec41470_3400_1_1552

@[reducible] noncomputable def ec41470_3400_1_1561 :
    Nat :=
  ec41470_3400_1_10 ec41470_3400_1_1548

@[reducible] noncomputable def ec41470_3400_1_1562 :
    Nat :=
  ec41470_3400_1_15 ec41470_3400_1_1549

@[reducible] noncomputable def ec41470_3400_1_1563 :
    Nat :=
  Nat.add ec41470_3400_1_1269 ec41470_3400_1_1182

@[reducible] noncomputable def ec41470_3400_1_1564 :
    Nat :=
  Nat.add ec41470_3400_1_1230 ec41470_3400_1_1236

@[reducible] noncomputable def ec41470_3400_1_1565 :
    Nat :=
  Nat.add ec41470_3400_1_1211 ec41470_3400_1_1258

@[reducible] noncomputable def ec41470_3400_1_1566 :
    Nat :=
  Nat.add ec41470_3400_1_1124 ec41470_3400_1_1302

@[reducible] noncomputable def ec41470_3400_1_1567 :
    Nat :=
  Nat.add ec41470_3400_1_1288 ec41470_3400_1_1169

@[reducible] noncomputable def ec41470_3400_1_1568 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 224395263999)) ec41470_3400_1_1563

@[reducible] noncomputable def ec41470_3400_1_1569 :
    Nat :=
  Nat.add ec41470_3400_1_1117 ec41470_3400_1_1317

@[reducible] noncomputable def ec41470_3400_1_1570 :
    Nat :=
  Nat.add ec41470_3400_1_1116 ec41470_3400_1_1318

@[reducible] noncomputable def ec41470_3400_1_1571 :
    Nat :=
  ec41470_3400_1_30 ec41470_3400_1_1566

@[reducible] noncomputable def ec41470_3400_1_1575 :
    Nat :=
  ec41470_3400_1_1261 ec41470_3400_1_1260

@[reducible] noncomputable def ec41470_3400_1_1576 :
    Nat :=
  Nat.add ec41470_3400_1_1064 ec41470_3400_1_1389

@[reducible] noncomputable def ec41470_3400_1_1577 :
    Nat :=
  Nat.add ec41470_3400_1_1063 ec41470_3400_1_1387

@[reducible] noncomputable def ec41470_3400_1_1578 :
    Nat :=
  Nat.add ec41470_3400_1_1296 ec41470_3400_1_1218

@[reducible] noncomputable def ec41470_3400_1_1579 :
    Nat :=
  Nat.add ec41470_3400_1_1289 ec41470_3400_1_1231

@[reducible] noncomputable def ec41470_3400_1_1580 :
    Nat :=
  Nat.add ec41470_3400_1_1125 ec41470_3400_1_1350

@[reducible] noncomputable def ec41470_3400_1_1581 :
    Nat :=
  ec41470_3400_1_10 ec41470_3400_1_1578

@[reducible] noncomputable def ec41470_3400_1_1582 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 13235371219353512345574)) ec41470_3400_1_1580

@[reducible] noncomputable def ec41470_3400_1_1583 :
    Nat :=
  ec41470_3400_1_7 ec41470_3400_1_1579

@[reducible] noncomputable def ec41470_3400_1_1584 :
    Nat :=
  Nat.add ec41470_3400_1_1349 ec41470_3400_1_1167

@[reducible] noncomputable def ec41470_3400_1_1585 :
    Nat :=
  Nat.add ec41470_3400_1_1264 ec41470_3400_1_1279

@[reducible] noncomputable def ec41470_3400_1_1586 :
    Nat :=
  Nat.add ec41470_3400_1_1295 ec41470_3400_1_1243

@[reducible] noncomputable def ec41470_3400_1_1587 :
    Nat :=
  Nat.add ec41470_3400_1_1263 ec41470_3400_1_1277

@[reducible] noncomputable def ec41470_3400_1_1588 :
    Nat :=
  Nat.add ec41470_3400_1_1362 ec41470_3400_1_1128

@[reducible] noncomputable def ec41470_3400_1_1589 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → OAI.NumberTheory.ABC.Effective.Fold.Plan p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 90886812) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 90886812) ec41470_3400_1_443) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 90886812) ec41470_3400_1_443 (ec41470_3400_1_180 p) (ec41470_3400_1_1540 p r)

@[reducible] noncomputable def ec41470_3400_1_1590 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → OAI.NumberTheory.ABC.Effective.Fold.Plan p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 90939804) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 90939804) ec41470_3400_1_453) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 90939804) ec41470_3400_1_453 (ec41470_3400_1_180 p) (ec41470_3400_1_1538 p r)

@[reducible] noncomputable def ec41470_3400_1_1591 :
    Nat :=
  Nat.add ec41470_3400_1_1305 ec41470_3400_1_1241

@[reducible] noncomputable def ec41470_3400_1_1592 :
    Nat :=
  Nat.add ec41470_3400_1_1294 ec41470_3400_1_1247

@[reducible] noncomputable def ec41470_3400_1_1593 :
    Nat :=
  Nat.add ec41470_3400_1_1340 ec41470_3400_1_1186

@[reducible] noncomputable def ec41470_3400_1_1594 :
    Nat :=
  ec41470_3400_1_10 ec41470_3400_1_1584

@[reducible] noncomputable def ec41470_3400_1_1595 :
    Nat :=
  ec41470_3400_1_30 ec41470_3400_1_1586

@[reducible] noncomputable def ec41470_3400_1_1596 :
    Nat :=
  Nat.add ec41470_3400_1_1278 ec41470_3400_1_1284

@[reducible] noncomputable def ec41470_3400_1_1597 :
    Nat :=
  ec41470_3400_1_35 ec41470_3400_1_1593

@[reducible] noncomputable def ec41470_3400_1_1598 :
    Nat :=
  ec41470_3400_1_7 ec41470_3400_1_1592

@[reducible] noncomputable def ec41470_3400_1_1599 :
    Nat :=
  ec41470_3400_1_10 ec41470_3400_1_1591

@[reducible] noncomputable def ec41470_3400_1_1600 :
    Nat :=
  Nat.add ec41470_3400_1_1171 ec41470_3400_1_1369

@[reducible] noncomputable def ec41470_3400_1_1601 :
    Nat :=
  Nat.add ec41470_3400_1_1282 ec41470_3400_1_1290

@[reducible] noncomputable def ec41470_3400_1_1602 :
    Nat :=
  Nat.add ec41470_3400_1_1359 ec41470_3400_1_1187

@[reducible] noncomputable def ec41470_3400_1_1603 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 26470742438707112345574)) ec41470_3400_1_1600

@[reducible] noncomputable def ec41470_3400_1_1604 :
    Nat :=
  Nat.add ec41470_3400_1_1364 ec41470_3400_1_1201

@[reducible] noncomputable def ec41470_3400_1_1605 :
    Nat :=
  Nat.add ec41470_3400_1_1313 ec41470_3400_1_1265

@[reducible] noncomputable def ec41470_3400_1_1606 :
    Nat :=
  Nat.add ec41470_3400_1_1324 ec41470_3400_1_1254

@[reducible] noncomputable def ec41470_3400_1_1607 :
    Nat :=
  Nat.add ec41470_3400_1_1386 ec41470_3400_1_1169

@[reducible] noncomputable def ec41470_3400_1_1608 :
    Nat :=
  Nat.add ec41470_3400_1_1375 ec41470_3400_1_1178

@[reducible] noncomputable def ec41470_3400_1_1609 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 262963199)) ec41470_3400_1_1601

@[reducible] noncomputable def ec41470_3400_1_1610 :
    Nat :=
  Nat.add ec41470_3400_1_1320 ec41470_3400_1_1268

@[reducible] noncomputable def ec41470_3400_1_1611 :
    Nat :=
  ec41470_3400_1_27 ec41470_3400_1_1604

@[reducible] noncomputable def ec41470_3400_1_1612 :
    Nat :=
  ec41470_3400_1_30 ec41470_3400_1_1606

@[reducible] noncomputable def ec41470_3400_1_1613 :
    Nat :=
  ec41470_3400_1_10 ec41470_3400_1_1608

@[reducible] noncomputable def ec41470_3400_1_1614 :
    Nat :=
  ec41470_3400_1_7 ec41470_3400_1_1605

@[reducible] noncomputable def ec41470_3400_1_1615 :
    Nat :=
  Nat.add ec41470_3400_1_1326 ec41470_3400_1_1266

@[reducible] noncomputable def ec41470_3400_1_1616 :
    Nat :=
  Nat.add ec41470_3400_1_1336 ec41470_3400_1_1257

@[reducible] noncomputable def ec41470_3400_1_1617 :
    Nat :=
  Nat.add ec41470_3400_1_1301 ec41470_3400_1_1288

@[reducible] noncomputable def ec41470_3400_1_1618 :
    Nat :=
  ec41470_3400_1_10 ec41470_3400_1_1610

@[reducible] noncomputable def ec41470_3400_1_1620 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → OAI.NumberTheory.ABC.Effective.Fold.Plan p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 19403257560140390905493542400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19403257560140390905493542400) ec41470_3400_1_448) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 19403257560140390905493542400) ec41470_3400_1_448 (ec41470_3400_1_1050 p) (ec41470_3400_1_1405 p r)

@[reducible] noncomputable def ec41470_3400_1_1621 :
    Nat :=
  ec41470_3400_1_30 ec41470_3400_1_1617

@[reducible] noncomputable def ec41470_3400_1_1622 :
    Nat :=
  ec41470_3400_1_10 ec41470_3400_1_1616

@[reducible] noncomputable def ec41470_3400_1_1623 :
    Nat :=
  ec41470_3400_1_7 ec41470_3400_1_1615

@[reducible] noncomputable def ec41470_3400_1_1624 :
    Nat :=
  Nat.add ec41470_3400_1_1335 ec41470_3400_1_1276

@[reducible] noncomputable def ec41470_3400_1_1625 :
    Nat :=
  Nat.add ec41470_3400_1_1300 ec41470_3400_1_1315

@[reducible] noncomputable def ec41470_3400_1_1626 :
    Nat :=
  Nat.add ec41470_3400_1_1404 ec41470_3400_1_1197

@[reducible] noncomputable def ec41470_3400_1_1627 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 22439532799)) ec41470_3400_1_1625

@[reducible] noncomputable def ec41470_3400_1_1628 :
    Nat :=
  ec41470_3400_1_30 ec41470_3400_1_1624

@[reducible] noncomputable def ec41470_3400_1_1629 :
    Nat :=
  Nat.add ec41470_3400_1_1086 ec41470_3400_1_1469

@[reducible] noncomputable def ec41470_3400_1_1631 :
    Nat :=
  Nat.add ec41470_3400_1_1352 ec41470_3400_1_1275

@[reducible] noncomputable def ec41470_3400_1_1632 :
    Nat :=
  ec41470_3400_1_7 ec41470_3400_1_1626

@[reducible] noncomputable def ec41470_3400_1_1633 :
    Nat :=
  ec41470_3400_1_10 ec41470_3400_1_1629

@[reducible] noncomputable def ec41470_3400_1_1634 :
    Nat :=
  ec41470_3400_1_30 ec41470_3400_1_1631

@[reducible] noncomputable def ec41470_3400_1_1635 :
    Nat :=
  Nat.add ec41470_3400_1_1400 ec41470_3400_1_1229

@[reducible] noncomputable def ec41470_3400_1_1636 :
    Nat :=
  Nat.add ec41470_3400_1_1478 ec41470_3400_1_1109

@[reducible] noncomputable def ec41470_3400_1_1637 :
    Nat :=
  Nat.add ec41470_3400_1_1424 ec41470_3400_1_1214

@[reducible] noncomputable def ec41470_3400_1_1638 :
    Nat :=
  Nat.add ec41470_3400_1_1094 ec41470_3400_1_1488

@[reducible] noncomputable def ec41470_3400_1_1639 :
    Nat :=
  Nat.add ec41470_3400_1_1321 ec41470_3400_1_1331

@[reducible] noncomputable def ec41470_3400_1_1640 :
    Nat :=
  Nat.add ec41470_3400_1_1456 ec41470_3400_1_1163

@[reducible] noncomputable def ec41470_3400_1_1641 :
    Nat :=
  Nat.add ec41470_3400_1_1338 ec41470_3400_1_1312

@[reducible] noncomputable def ec41470_3400_1_1644 :
    Nat :=
  ec41470_3400_1_10 ec41470_3400_1_1640

@[reducible] noncomputable def ec41470_3400_1_1645 :
    Nat :=
  ec41470_3400_1_30 ec41470_3400_1_1637

@[reducible] noncomputable def ec41470_3400_1_1646 :
    Nat :=
  ec41470_3400_1_7 ec41470_3400_1_1638

@[reducible] noncomputable def ec41470_3400_1_1647 :
    Nat :=
  ec41470_3400_1_7 ec41470_3400_1_1641

@[reducible] noncomputable def ec41470_3400_1_1648 :
    Nat :=
  Nat.add ec41470_3400_1_1227 ec41470_3400_1_1429

@[reducible] noncomputable def ec41470_3400_1_1649 :
    Nat :=
  Nat.add ec41470_3400_1_1327 ec41470_3400_1_1334

@[reducible] noncomputable def ec41470_3400_1_1650 :
    Nat :=
  Nat.add ec41470_3400_1_1342 ec41470_3400_1_1322

@[reducible] noncomputable def ec41470_3400_1_1653 :
    Nat :=
  Nat.add ec41470_3400_1_1428 ec41470_3400_1_1238

@[reducible] noncomputable def ec41470_3400_1_1654 :
    Nat :=
  Nat.add ec41470_3400_1_1106 ec41470_3400_1_1499

@[reducible] noncomputable def ec41470_3400_1_1655 :
    Nat :=
  Nat.add ec41470_3400_1_1495 ec41470_3400_1_1129

@[reducible] noncomputable def ec41470_3400_1_1656 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 90874012) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 90874012) ec41470_3400_1_451) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 90874012) ec41470_3400_1_451 ec41470_3400_1_725 (ec41470_3400_1_1547 p)

@[reducible] noncomputable def ec41470_3400_1_1657 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → OAI.NumberTheory.ABC.Effective.Fold.Plan p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1953196044831649394388800184242807518080000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1953196044831649394388800184242807518080000) ec41470_3400_1_452) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1953196044831649394388800184242807518080000) ec41470_3400_1_452 (ec41470_3400_1_1050 p) (ec41470_3400_1_1483 p r)

@[reducible] noncomputable def ec41470_3400_1_1658 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → OAI.NumberTheory.ABC.Effective.Fold.Plan p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 976598022415821463316910285784542982988800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_454) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_454 (ec41470_3400_1_1050 p) (ec41470_3400_1_1484 p r)

@[reducible] noncomputable def ec41470_3400_1_1659 :
    Nat :=
  ec41470_3400_1_10 ec41470_3400_1_1650

@[reducible] noncomputable def ec41470_3400_1_1660 :
    Nat :=
  ec41470_3400_1_10 ec41470_3400_1_1648

@[reducible] noncomputable def ec41470_3400_1_1661 :
    Nat :=
  Nat.add ec41470_3400_1_1316 ec41470_3400_1_1361

@[reducible] noncomputable def ec41470_3400_1_1662 :
    Nat :=
  ec41470_3400_1_30 ec41470_3400_1_1654

@[reducible] noncomputable def ec41470_3400_1_1664 :
    Nat :=
  Nat.add ec41470_3400_1_1193 ec41470_3400_1_1473

@[reducible] noncomputable def ec41470_3400_1_1665 :
    Nat :=
  Nat.add ec41470_3400_1_1501 ec41470_3400_1_1133

@[reducible] noncomputable def ec41470_3400_1_1666 :
    Nat :=
  Nat.add ec41470_3400_1_1055 ec41470_3400_1_1507

@[reducible] noncomputable def ec41470_3400_1_1667 :
    Nat :=
  Nat.add ec41470_3400_1_1343 ec41470_3400_1_1348

@[reducible] noncomputable def ec41470_3400_1_1668 :
    Nat :=
  Nat.add ec41470_3400_1_1439 ec41470_3400_1_1245

@[reducible] noncomputable def ec41470_3400_1_1669 :
    Nat :=
  Nat.add ec41470_3400_1_1357 ec41470_3400_1_1337

@[reducible] noncomputable def ec41470_3400_1_1670 :
    Nat :=
  Nat.add ec41470_3400_1_1351 ec41470_3400_1_1346

@[reducible] noncomputable def ec41470_3400_1_1671 :
    Nat :=
  Nat.add ec41470_3400_1_1307 ec41470_3400_1_1391

@[reducible] noncomputable def ec41470_3400_1_1672 :
    Nat :=
  Nat.add ec41470_3400_1_1239 ec41470_3400_1_1454

@[reducible] noncomputable def ec41470_3400_1_1673 :
    Nat :=
  Nat.add ec41470_3400_1_1449 ec41470_3400_1_1250

@[reducible] noncomputable def ec41470_3400_1_1674 :
    Nat :=
  Nat.add ec41470_3400_1_1380 ec41470_3400_1_1311

@[reducible] noncomputable def ec41470_3400_1_1675 :
    Nat :=
  ec41470_3400_1_35 ec41470_3400_1_1670

@[reducible] noncomputable def ec41470_3400_1_1676 :
    Nat :=
  ec41470_3400_1_30 ec41470_3400_1_1669

@[reducible] noncomputable def ec41470_3400_1_1677 :
    Nat :=
  Nat.add ec41470_3400_1_1213 ec41470_3400_1_1487

@[reducible] noncomputable def ec41470_3400_1_1678 :
    Nat :=
  Nat.add ec41470_3400_1_1353 ec41470_3400_1_1347

@[reducible] noncomputable def ec41470_3400_1_1679 :
    Nat :=
  Nat.add ec41470_3400_1_1325 ec41470_3400_1_1374

@[reducible] noncomputable def ec41470_3400_1_1680 :
    Nat :=
  ec41470_3400_1_7 ec41470_3400_1_1672

@[reducible] noncomputable def ec41470_3400_1_1681 :
    Nat :=
  ec41470_3400_1_10 ec41470_3400_1_1674

@[reducible] noncomputable def ec41470_3400_1_1682 :
    Nat :=
  Nat.add ec41470_3400_1_1409 ec41470_3400_1_1308

@[reducible] noncomputable def ec41470_3400_1_1683 :
    Nat :=
  ec41470_3400_1_10 ec41470_3400_1_1678

@[reducible] noncomputable def ec41470_3400_1_1684 :
    Nat :=
  ec41470_3400_1_10 ec41470_3400_1_1679

@[reducible] noncomputable def ec41470_3400_1_1685 :
    Nat :=
  Nat.add ec41470_3400_1_1319 ec41470_3400_1_1399

@[reducible] noncomputable def ec41470_3400_1_1686 :
    Nat :=
  Nat.add ec41470_3400_1_1249 ec41470_3400_1_1470

@[reducible] noncomputable def ec41470_3400_1_1687 :
    Nat :=
  Nat.add ec41470_3400_1_1363 ec41470_3400_1_1358

@[reducible] noncomputable def ec41470_3400_1_1688 :
    Nat :=
  ec41470_3400_1_7 ec41470_3400_1_1682

@[reducible] noncomputable def ec41470_3400_1_1689 :
    Nat :=
  Nat.add ec41470_3400_1_1309 ec41470_3400_1_1430

@[reducible] noncomputable def ec41470_3400_1_1690 :
    Nat :=
  Nat.add ec41470_3400_1_1475 ec41470_3400_1_1255

@[reducible] noncomputable def ec41470_3400_1_1691 :
    Nat :=
  Nat.add ec41470_3400_1_1224 ec41470_3400_1_1498

@[reducible] noncomputable def ec41470_3400_1_1692 :
    Nat :=
  ec41470_3400_1_40 ec41470_3400_1_1687

@[reducible] noncomputable def ec41470_3400_1_1693 :
    Nat :=
  ec41470_3400_1_7 ec41470_3400_1_1685

@[reducible] noncomputable def ec41470_3400_1_1694 :
    Nat :=
  ec41470_3400_1_30 ec41470_3400_1_1686

@[reducible] noncomputable def ec41470_3400_1_1695 :
    Nat :=
  Nat.add ec41470_3400_1_1354 ec41470_3400_1_1373

@[reducible] noncomputable def ec41470_3400_1_1696 :
    Nat :=
  Nat.add ec41470_3400_1_1370 ec41470_3400_1_1360

@[reducible] noncomputable def ec41470_3400_1_1697 :
    Nat :=
  ec41470_3400_1_10 ec41470_3400_1_1689

@[reducible] noncomputable def ec41470_3400_1_1698 :
    Nat :=
  Nat.add ec41470_3400_1_1329 ec41470_3400_1_1421

@[reducible] noncomputable def ec41470_3400_1_1699 :
    Nat :=
  ec41470_3400_1_40 ec41470_3400_1_1695

@[reducible] noncomputable def ec41470_3400_1_1700 :
    Nat :=
  ec41470_3400_1_27 ec41470_3400_1_1696

@[reducible] noncomputable def ec41470_3400_1_1701 :
    Nat :=
  Nat.add ec41470_3400_1_1486 ec41470_3400_1_1271

@[reducible] noncomputable def ec41470_3400_1_1702 :
    Nat :=
  Nat.add ec41470_3400_1_1299 ec41470_3400_1_1458

@[reducible] noncomputable def ec41470_3400_1_1703 :
    Nat :=
  Nat.add ec41470_3400_1_1071 ec41470_3400_1_1532

@[reducible] noncomputable def ec41470_3400_1_1704 :
    Nat :=
  Nat.add ec41470_3400_1_1432 ec41470_3400_1_1330

@[reducible] noncomputable def ec41470_3400_1_1705 :
    Nat :=
  Nat.add ec41470_3400_1_1388 ec41470_3400_1_1368

@[reducible] noncomputable def ec41470_3400_1_1706 :
    Nat :=
  Nat.add ec41470_3400_1_1345 ec41470_3400_1_1417

@[reducible] noncomputable def ec41470_3400_1_1707 :
    Nat :=
  ec41470_3400_1_7 ec41470_3400_1_1702

@[reducible] noncomputable def ec41470_3400_1_1708 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 90874012) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 90874012) ec41470_3400_1_483) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 90874012) ec41470_3400_1_483 ec41470_3400_1_62 (ec41470_3400_1_1656 p)

@[reducible] noncomputable def ec41470_3400_1_1709 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → OAI.NumberTheory.ABC.Effective.Fold.Plan p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 90939804) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 90939804) ec41470_3400_1_480) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 90939804) ec41470_3400_1_480 ec41470_3400_1_725 (ec41470_3400_1_1590 p r)

@[reducible] noncomputable def ec41470_3400_1_1710 :
    Nat :=
  Nat.add ec41470_3400_1_1367 ec41470_3400_1_1392

@[reducible] noncomputable def ec41470_3400_1_1711 :
    Nat :=
  Nat.add ec41470_3400_1_1341 ec41470_3400_1_1427

@[reducible] noncomputable def ec41470_3400_1_1712 :
    Nat :=
  Nat.add ec41470_3400_1_1365 ec41470_3400_1_1395

@[reducible] noncomputable def ec41470_3400_1_1713 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → OAI.NumberTheory.ABC.Effective.Fold.Plan p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 90886812) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 90886812) ec41470_3400_1_465) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 90886812) ec41470_3400_1_465 ec41470_3400_1_725 (ec41470_3400_1_1589 p r)

@[reducible] noncomputable def ec41470_3400_1_1714 :
    Nat :=
  Nat.add ec41470_3400_1_1383 ec41470_3400_1_1371

@[reducible] noncomputable def ec41470_3400_1_1715 :
    Nat :=
  ec41470_3400_1_30 ec41470_3400_1_1704

@[reducible] noncomputable def ec41470_3400_1_1716 :
    Nat :=
  ec41470_3400_1_7 ec41470_3400_1_1705

@[reducible] noncomputable def ec41470_3400_1_1717 :
    Nat :=
  ec41470_3400_1_10 ec41470_3400_1_1706

@[reducible] noncomputable def ec41470_3400_1_1718 :
    Nat :=
  ec41470_3400_1_34 ec41470_3400_1_1714

@[reducible] noncomputable def ec41470_3400_1_1719 :
    Nat :=
  ec41470_3400_1_30 ec41470_3400_1_1711

@[reducible] noncomputable def ec41470_3400_1_1720 :
    Nat :=
  ec41470_3400_1_7 ec41470_3400_1_1710

@[reducible] noncomputable def ec41470_3400_1_1721 :
    Nat :=
  ec41470_3400_1_10 ec41470_3400_1_1712

@[reducible] noncomputable def ec41470_3400_1_1723 :
    Nat :=
  Nat.add ec41470_3400_1_1372 ec41470_3400_1_1402

@[reducible] noncomputable def ec41470_3400_1_1724 :
    Nat :=
  Nat.add ec41470_3400_1_1087 ec41470_3400_1_1536

@[reducible] noncomputable def ec41470_3400_1_1725 :
    Nat :=
  Nat.add ec41470_3400_1_1339 ec41470_3400_1_1450

@[reducible] noncomputable def ec41470_3400_1_1726 :
    Nat :=
  Nat.add ec41470_3400_1_1323 ec41470_3400_1_1468

@[reducible] noncomputable def ec41470_3400_1_1727 :
    Nat :=
  ec41470_3400_1_10 ec41470_3400_1_1724

@[reducible] noncomputable def ec41470_3400_1_1728 :
    Nat :=
  ec41470_3400_1_7 ec41470_3400_1_1725

@[reducible] noncomputable def ec41470_3400_1_1729 :
    Nat :=
  ec41470_3400_1_34 ec41470_3400_1_1723

@[reducible] noncomputable def ec41470_3400_1_1730 :
    Nat :=
  Nat.add ec41470_3400_1_1393 ec41470_3400_1_1401

@[reducible] noncomputable def ec41470_3400_1_1731 :
    Nat :=
  Nat.add ec41470_3400_1_1045 ec41470_3400_1_1570

@[reducible] noncomputable def ec41470_3400_1_1732 :
    Nat :=
  ec41470_3400_1_30 ec41470_3400_1_1726

@[reducible] noncomputable def ec41470_3400_1_1733 :
    Nat :=
  Nat.add ec41470_3400_1_1046 ec41470_3400_1_1569

@[reducible] noncomputable def ec41470_3400_1_1734 :
    Nat :=
  Nat.add ec41470_3400_1_1093 ec41470_3400_1_1543

@[reducible] noncomputable def ec41470_3400_1_1735 :
    Nat :=
  Nat.add ec41470_3400_1_1407 ec41470_3400_1_1394

@[reducible] noncomputable def ec41470_3400_1_1736 :
    Nat :=
  Nat.add ec41470_3400_1_1381 ec41470_3400_1_1422

@[reducible] noncomputable def ec41470_3400_1_1737 :
    Nat :=
  Nat.add ec41470_3400_1_1396 ec41470_3400_1_1423

@[reducible] noncomputable def ec41470_3400_1_1738 :
    Nat :=
  ec41470_3400_1_30 ec41470_3400_1_1735

@[reducible] noncomputable def ec41470_3400_1_1739 :
    Nat :=
  ec41470_3400_1_7 ec41470_3400_1_1736

@[reducible] noncomputable def ec41470_3400_1_1740 :
    Nat :=
  ec41470_3400_1_7 ec41470_3400_1_1734

@[reducible] noncomputable def ec41470_3400_1_1742 :
    Nat :=
  Nat.add ec41470_3400_1_1356 ec41470_3400_1_1463

@[reducible] noncomputable def ec41470_3400_1_1744 :
    Nat :=
  ec41470_3400_1_30 ec41470_3400_1_1737

@[reducible] noncomputable def ec41470_3400_1_1745 :
    Nat :=
  Nat.add ec41470_3400_1_1105 ec41470_3400_1_1556

@[reducible] noncomputable def ec41470_3400_1_1746 :
    Nat :=
  ec41470_3400_1_30 ec41470_3400_1_1742

@[reducible] noncomputable def ec41470_3400_1_1747 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → OAI.NumberTheory.ABC.Effective.Fold.Plan p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 19403257560140390905493542400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19403257560140390905493542400) ec41470_3400_1_474) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 19403257560140390905493542400) ec41470_3400_1_474 (ec41470_3400_1_757 p) (ec41470_3400_1_1620 p r)

@[reducible] noncomputable def ec41470_3400_1_1748 :
    Nat :=
  Nat.add ec41470_3400_1_1426 ec41470_3400_1_1413

@[reducible] noncomputable def ec41470_3400_1_1749 :
    Nat :=
  ec41470_3400_1_30 ec41470_3400_1_1745

@[reducible] noncomputable def ec41470_3400_1_1750 :
    Nat :=
  Nat.add ec41470_3400_1_1420 ec41470_3400_1_1425

@[reducible] noncomputable def ec41470_3400_1_1751 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 1638399)) ec41470_3400_1_1748

@[reducible] noncomputable def ec41470_3400_1_1752 :
    Nat :=
  Nat.add ec41470_3400_1_1410 ec41470_3400_1_1444

@[reducible] noncomputable def ec41470_3400_1_1753 :
    Nat :=
  Nat.add ec41470_3400_1_1546 ec41470_3400_1_1198

@[reducible] noncomputable def ec41470_3400_1_1754 :
    Nat :=
  Nat.add ec41470_3400_1_1472 ec41470_3400_1_1390

@[reducible] noncomputable def ec41470_3400_1_1755 :
    Nat :=
  ec41470_3400_1_30 ec41470_3400_1_1752

@[reducible] noncomputable def ec41470_3400_1_1756 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 90874012) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 90874012) ec41470_3400_1_497) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 90874012) ec41470_3400_1_497 ec41470_3400_1_59 (ec41470_3400_1_1708 p)

@[reducible] noncomputable def ec41470_3400_1_1757 :
    Nat :=
  ec41470_3400_1_7 ec41470_3400_1_1754

@[reducible] noncomputable def ec41470_3400_1_1758 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → OAI.NumberTheory.ABC.Effective.Fold.Plan p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 90886812) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 90886812) ec41470_3400_1_505) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 90886812) ec41470_3400_1_505 ec41470_3400_1_62 (ec41470_3400_1_1713 p r)

@[reducible] noncomputable def ec41470_3400_1_1759 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → OAI.NumberTheory.ABC.Effective.Fold.Plan p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 90939804) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 90939804) ec41470_3400_1_501) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 90939804) ec41470_3400_1_501 ec41470_3400_1_62 (ec41470_3400_1_1709 p r)

@[reducible] noncomputable def ec41470_3400_1_1760 :
    Nat :=
  ec41470_3400_1_10 ec41470_3400_1_1753

@[reducible] noncomputable def ec41470_3400_1_1761 :
    Nat :=
  Nat.add ec41470_3400_1_1443 ec41470_3400_1_1436

@[reducible] noncomputable def ec41470_3400_1_1762 :
    Nat :=
  Nat.add ec41470_3400_1_1558 ec41470_3400_1_1209

@[reducible] noncomputable def ec41470_3400_1_1763 :
    Nat :=
  ec41470_3400_1_19 ec41470_3400_1_1761

@[reducible] noncomputable def ec41470_3400_1_1764 :
    Nat :=
  Nat.add ec41470_3400_1_1442 ec41470_3400_1_1447

@[reducible] noncomputable def ec41470_3400_1_1767 :
    Nat :=
  ec41470_3400_1_7 ec41470_3400_1_1762

@[reducible] noncomputable def ec41470_3400_1_1768 :
    Nat :=
  Nat.add ec41470_3400_1_1490 ec41470_3400_1_1406

@[reducible] noncomputable def ec41470_3400_1_1769 :
    Nat :=
  Nat.add ec41470_3400_1_1455 ec41470_3400_1_1445

@[reducible] noncomputable def ec41470_3400_1_1770 :
    Nat :=
  Nat.add ec41470_3400_1_1434 ec41470_3400_1_1462

@[reducible] noncomputable def ec41470_3400_1_1771 :
    Nat :=
  Nat.add ec41470_3400_1_1452 ec41470_3400_1_1459

@[reducible] noncomputable def ec41470_3400_1_1772 :
    Nat :=
  Nat.add ec41470_3400_1_1564 ec41470_3400_1_1225

@[reducible] noncomputable def ec41470_3400_1_1773 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → OAI.NumberTheory.ABC.Effective.Fold.Plan p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1953196044831649394388800184242807518080000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1953196044831649394388800184242807518080000) ec41470_3400_1_472) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1953196044831649394388800184242807518080000) ec41470_3400_1_472 (ec41470_3400_1_757 p) (ec41470_3400_1_1657 p r)

@[reducible] noncomputable def ec41470_3400_1_1774 :
    Nat :=
  ec41470_3400_1_30 ec41470_3400_1_1768

@[reducible] noncomputable def ec41470_3400_1_1775 :
    Nat :=
  ec41470_3400_1_10 ec41470_3400_1_1770

@[reducible] noncomputable def ec41470_3400_1_1776 :
    Nat :=
  ec41470_3400_1_19 ec41470_3400_1_1769

@[reducible] noncomputable def ec41470_3400_1_1777 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → OAI.NumberTheory.ABC.Effective.Fold.Plan p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 976598022415821463316910285784542982988800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_479) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_479 (ec41470_3400_1_757 p) (ec41470_3400_1_1658 p r)

@[reducible] noncomputable def ec41470_3400_1_1778 :
    Nat :=
  ec41470_3400_1_30 ec41470_3400_1_1772

@[reducible] noncomputable def ec41470_3400_1_1779 :
    Nat :=
  Nat.add ec41470_3400_1_1188 ec41470_3400_1_1575

@[reducible] noncomputable def ec41470_3400_1_1780 :
    Nat :=
  Nat.add ec41470_3400_1_1474 ec41470_3400_1_1457

@[reducible] noncomputable def ec41470_3400_1_1781 :
    Nat :=
  ec41470_3400_1_10 ec41470_3400_1_1779

@[reducible] noncomputable def ec41470_3400_1_1782 :
    Nat :=
  Nat.add ec41470_3400_1_1173 ec41470_3400_1_1588

@[reducible] noncomputable def ec41470_3400_1_1783 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 838860799)) ec41470_3400_1_1780

@[reducible] noncomputable def ec41470_3400_1_1784 :
    Nat :=
  Nat.add ec41470_3400_1_1467 ec41470_3400_1_1476

@[reducible] noncomputable def ec41470_3400_1_1785 :
    Nat :=
  ec41470_3400_1_40 ec41470_3400_1_1782

@[reducible] noncomputable def ec41470_3400_1_1786 :
    Nat :=
  ec41470_3400_1_7 ec41470_3400_1_1784

@[reducible] noncomputable def ec41470_3400_1_1787 :
    Nat :=
  Nat.add ec41470_3400_1_1585 ec41470_3400_1_1208

@[reducible] noncomputable def ec41470_3400_1_1789 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 90874012) ec41470_3400_1_515 (ec41470_3400_1_1756 p)

@[reducible] noncomputable def ec41470_3400_1_1798 :
    Nat :=
  Nat.add ec41470_3400_1_1587 ec41470_3400_1_1221

@[reducible] noncomputable def ec41470_3400_1_1803 :
    Nat :=
  ec41470_3400_1_10 ec41470_3400_1_1787

@[reducible] noncomputable def ec41470_3400_1_1804 :
    Nat :=
  Nat.add ec41470_3400_1_1480 ec41470_3400_1_1492

@[reducible] noncomputable def ec41470_3400_1_1805 :
    Nat :=
  ec41470_3400_1_7 ec41470_3400_1_1798

@[reducible] noncomputable def ec41470_3400_1_1806 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → OAI.NumberTheory.ABC.Effective.Fold.Plan p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 90886812) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 90886812) ec41470_3400_1_516) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 90886812) ec41470_3400_1_516 ec41470_3400_1_59 (ec41470_3400_1_1758 p r)

@[reducible] noncomputable def ec41470_3400_1_1807 :
    Nat :=
  Nat.add ec41470_3400_1_1190 ec41470_3400_1_1607

@[reducible] noncomputable def ec41470_3400_1_1808 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → OAI.NumberTheory.ABC.Effective.Fold.Plan p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 90939804) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 90939804) ec41470_3400_1_532) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 90939804) ec41470_3400_1_532 ec41470_3400_1_59 (ec41470_3400_1_1759 p r)

@[reducible] noncomputable def ec41470_3400_1_1809 :
    Nat :=
  ec41470_3400_1_30 ec41470_3400_1_1804

@[reducible] noncomputable def ec41470_3400_1_1810 :
    Nat :=
  Nat.add ec41470_3400_1_1596 ec41470_3400_1_1228

@[reducible] noncomputable def ec41470_3400_1_1811 :
    Nat :=
  ec41470_3400_1_34 ec41470_3400_1_1807

@[reducible] noncomputable def ec41470_3400_1_1812 :
    Nat :=
  ec41470_3400_1_30 ec41470_3400_1_1810

@[reducible] noncomputable def ec41470_3400_1_1813 :
    Nat :=
  Nat.add ec41470_3400_1_1537 ec41470_3400_1_1366

@[reducible] noncomputable def ec41470_3400_1_1814 :
    Nat :=
  ec41470_3400_1_10 ec41470_3400_1_1813

@[reducible] noncomputable def ec41470_3400_1_1816 :
    Nat :=
  Nat.add ec41470_3400_1_1557 ec41470_3400_1_1379

@[reducible] noncomputable def ec41470_3400_1_1817 :
    Nat :=
  Nat.add ec41470_3400_1_1660 ec41470_3400_1_1147

@[reducible] noncomputable def ec41470_3400_1_1818 :
    Nat :=
  ec41470_3400_1_7 ec41470_3400_1_1816

@[reducible] noncomputable def ec41470_3400_1_1819 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → OAI.NumberTheory.ABC.Effective.Fold.Plan p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 19403257560140390905493542400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19403257560140390905493542400) ec41470_3400_1_502) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 19403257560140390905493542400) ec41470_3400_1_502 (ec41470_3400_1_720 p) (ec41470_3400_1_1747 p r)

@[reducible] noncomputable def ec41470_3400_1_1820 :
    Nat :=
  Nat.add ec41470_3400_1_1418 ec41470_3400_1_1545

@[reducible] noncomputable def ec41470_3400_1_1821 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 24)) ec41470_3400_1_1820

@[reducible] noncomputable def ec41470_3400_1_1826 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → OAI.NumberTheory.ABC.Effective.Fold.Plan p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 90939804) ec41470_3400_1_564 (ec41470_3400_1_1808 p r)

@[reducible] noncomputable def ec41470_3400_1_1831 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → OAI.NumberTheory.ABC.Effective.Fold.Plan p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 90886812) ec41470_3400_1_560 (ec41470_3400_1_1806 p r)

@[reducible] noncomputable def ec41470_3400_1_1843 :
    Nat :=
  Nat.add ec41470_3400_1_1565 ec41470_3400_1_1412

@[reducible] noncomputable def ec41470_3400_1_1851 :
    Nat :=
  Nat.add ec41470_3400_1_1680 ec41470_3400_1_1158

@[reducible] noncomputable def ec41470_3400_1_1852 :
    Nat :=
  Nat.add ec41470_3400_1_1440 ec41470_3400_1_1553

@[reducible] noncomputable def ec41470_3400_1_1853 :
    Nat :=
  ec41470_3400_1_30 ec41470_3400_1_1843

@[reducible] noncomputable def ec41470_3400_1_1854 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 6399)) ec41470_3400_1_1852

@[reducible] noncomputable def ec41470_3400_1_1855 :
    Nat :=
  Nat.add ec41470_3400_1_1491 ec41470_3400_1_1542

@[reducible] noncomputable def ec41470_3400_1_1856 :
    Nat :=
  Nat.add ec41470_3400_1_1291 ec41470_3400_1_1639

@[reducible] noncomputable def ec41470_3400_1_1857 :
    Nat :=
  Nat.add ec41470_3400_1_1694 ec41470_3400_1_1181

@[reducible] noncomputable def ec41470_3400_1_1858 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → OAI.NumberTheory.ABC.Effective.Fold.Plan p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 976598022415821463316910285784542982988800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_499) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_499 (ec41470_3400_1_720 p) (ec41470_3400_1_1777 p r)

@[reducible] noncomputable def ec41470_3400_1_1859 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → OAI.NumberTheory.ABC.Effective.Fold.Plan p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1953196044831649394388800184242807518080000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1953196044831649394388800184242807518080000) ec41470_3400_1_507) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1953196044831649394388800184242807518080000) ec41470_3400_1_507 (ec41470_3400_1_720 p) (ec41470_3400_1_1773 p r)

@[reducible] noncomputable def ec41470_3400_1_1860 :
    Nat :=
  Nat.add ec41470_3400_1_1465 ec41470_3400_1_1567

@[reducible] noncomputable def ec41470_3400_1_1861 :
    Nat :=
  ec41470_3400_1_7 ec41470_3400_1_1856

@[reducible] noncomputable def ec41470_3400_1_1862 :
    Nat :=
  Nat.add ec41470_3400_1_1661 ec41470_3400_1_1274

@[reducible] noncomputable def ec41470_3400_1_1863 :
    Nat :=
  ec41470_3400_1_37 ec41470_3400_1_1860

@[reducible] noncomputable def ec41470_3400_1_1864 :
    Nat :=
  Nat.add ec41470_3400_1_1297 ec41470_3400_1_1649

@[reducible] noncomputable def ec41470_3400_1_1865 :
    Nat :=
  Nat.add ec41470_3400_1_1497 ec41470_3400_1_1554

@[reducible] noncomputable def ec41470_3400_1_1866 :
    Nat :=
  Nat.add ec41470_3400_1_1496 ec41470_3400_1_1551

@[reducible] noncomputable def ec41470_3400_1_1867 :
    Nat :=
  ec41470_3400_1_10 ec41470_3400_1_1862

@[reducible] noncomputable def ec41470_3400_1_1868 :
    Nat :=
  ec41470_3400_1_10 ec41470_3400_1_1864

@[reducible] noncomputable def ec41470_3400_1_1869 :
    Nat :=
  Nat.add ec41470_3400_1_1671 ec41470_3400_1_1273

@[reducible] noncomputable def ec41470_3400_1_1870 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → OAI.NumberTheory.ABC.Effective.Fold.Plan p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 19403257560140390905493542400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19403257560140390905493542400) ec41470_3400_1_520) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 19403257560140390905493542400) ec41470_3400_1_520 (ec41470_3400_1_81 p r) (ec41470_3400_1_1819 p r)

@[reducible] noncomputable def ec41470_3400_1_1872 :
    Nat :=
  ec41470_3400_1_7 ec41470_3400_1_1869

@[reducible] noncomputable def ec41470_3400_1_1873 :
    Nat :=
  Nat.add ec41470_3400_1_1298 ec41470_3400_1_1667

@[reducible] noncomputable def ec41470_3400_1_1874 :
    Nat :=
  ec41470_3400_1_30 ec41470_3400_1_1873

@[reducible] noncomputable def ec41470_3400_1_1875 :
    Nat :=
  Nat.add ec41470_3400_1_1448 ec41470_3400_1_1602

@[reducible] noncomputable def ec41470_3400_1_1878 :
    Nat :=
  Nat.add ec41470_3400_1_1698 ec41470_3400_1_1283

@[reducible] noncomputable def ec41470_3400_1_1879 :
    Nat :=
  ec41470_3400_1_10 ec41470_3400_1_1875

@[reducible] noncomputable def ec41470_3400_1_1880 :
    Nat :=
  Nat.add ec41470_3400_1_1504 ec41470_3400_1_1576

@[reducible] noncomputable def ec41470_3400_1_1881 :
    Nat :=
  Nat.add ec41470_3400_1_1503 ec41470_3400_1_1577

@[reducible] noncomputable def ec41470_3400_1_1882 :
    Nat :=
  ec41470_3400_1_30 ec41470_3400_1_1878

@[reducible] noncomputable def ec41470_3400_1_1883 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → OAI.NumberTheory.ABC.Effective.Fold.Plan p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1953196044831649394388800184242807518080000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1953196044831649394388800184242807518080000) ec41470_3400_1_517) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1953196044831649394388800184242807518080000) ec41470_3400_1_517 (ec41470_3400_1_104 p r) (ec41470_3400_1_1859 p r)

@[reducible] noncomputable def ec41470_3400_1_1884 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → OAI.NumberTheory.ABC.Effective.Fold.Plan p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 976598022415821463316910285784542982988800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_529) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_529 (ec41470_3400_1_104 p r) (ec41470_3400_1_1858 p r)

@[reducible] noncomputable def ec41470_3400_1_1885 :
    Nat :=
  Nat.add ec41470_3400_1_1530 ec41470_3400_1_1559

@[reducible] noncomputable def ec41470_3400_1_1886 :
    Nat :=
  Nat.add ec41470_3400_1_1461 ec41470_3400_1_1636

@[reducible] noncomputable def ec41470_3400_1_1887 :
    Nat :=
  Nat.add ec41470_3400_1_1541 ec41470_3400_1_1562

@[reducible] noncomputable def ec41470_3400_1_1888 :
    Nat :=
  Nat.add ec41470_3400_1_1481 ec41470_3400_1_1635

@[reducible] noncomputable def ec41470_3400_1_1889 :
    Nat :=
  Nat.add ec41470_3400_1_1534 ec41470_3400_1_1571

@[reducible] noncomputable def ec41470_3400_1_1890 :
    Nat :=
  Nat.add ec41470_3400_1_1431 ec41470_3400_1_1668

@[reducible] noncomputable def ec41470_3400_1_1893 :
    Nat :=
  Nat.add ec41470_3400_1_1664 ec41470_3400_1_1435

@[reducible] noncomputable def ec41470_3400_1_1894 :
    Nat :=
  ec41470_3400_1_10 ec41470_3400_1_1886

@[reducible] noncomputable def ec41470_3400_1_1895 :
    Nat :=
  ec41470_3400_1_10 ec41470_3400_1_1888

@[reducible] noncomputable def ec41470_3400_1_1896 :
    Nat :=
  ec41470_3400_1_10 ec41470_3400_1_1890

@[reducible] noncomputable def ec41470_3400_1_1897 :
    Nat :=
  ec41470_3400_1_10 ec41470_3400_1_1893

@[reducible] noncomputable def ec41470_3400_1_1898 :
    Nat :=
  Nat.add ec41470_3400_1_1479 ec41470_3400_1_1655

@[reducible] noncomputable def ec41470_3400_1_1899 :
    Nat :=
  ec41470_3400_1_7 ec41470_3400_1_1898

@[reducible] noncomputable def ec41470_3400_1_1900 :
    Nat :=
  Nat.add ec41470_3400_1_1494 ec41470_3400_1_1653

@[reducible] noncomputable def ec41470_3400_1_1901 :
    Nat :=
  Nat.add ec41470_3400_1_1677 ec41470_3400_1_1466

@[reducible] noncomputable def ec41470_3400_1_1902 :
    Nat :=
  ec41470_3400_1_7 ec41470_3400_1_1900

@[reducible] noncomputable def ec41470_3400_1_1903 :
    Nat :=
  Nat.add ec41470_3400_1_1493 ec41470_3400_1_1665

@[reducible] noncomputable def ec41470_3400_1_1904 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → OAI.NumberTheory.ABC.Effective.Fold.Plan p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 19403257560140390905493542400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19403257560140390905493542400) ec41470_3400_1_551) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 19403257560140390905493542400) ec41470_3400_1_551 (ec41470_3400_1_580 p) (ec41470_3400_1_1870 p r)

@[reducible] noncomputable def ec41470_3400_1_1905 :
    Nat :=
  ec41470_3400_1_7 ec41470_3400_1_1901

@[reducible] noncomputable def ec41470_3400_1_1906 :
    Nat :=
  Nat.add ec41470_3400_1_1730 ec41470_3400_1_1384

@[reducible] noncomputable def ec41470_3400_1_1907 :
    Nat :=
  Nat.add ec41470_3400_1_1453 ec41470_3400_1_1690

@[reducible] noncomputable def ec41470_3400_1_1908 :
    Nat :=
  ec41470_3400_1_30 ec41470_3400_1_1903

@[reducible] noncomputable def ec41470_3400_1_1909 :
    Nat :=
  ec41470_3400_1_7 ec41470_3400_1_1907

@[reducible] noncomputable def ec41470_3400_1_1910 :
    Nat :=
  ec41470_3400_1_10 ec41470_3400_1_1906

@[reducible] noncomputable def ec41470_3400_1_1911 :
    Nat :=
  Nat.add ec41470_3400_1_1502 ec41470_3400_1_1673

@[reducible] noncomputable def ec41470_3400_1_1912 :
    Nat :=
  Nat.add ec41470_3400_1_1691 ec41470_3400_1_1477

@[reducible] noncomputable def ec41470_3400_1_1913 :
    Nat :=
  ec41470_3400_1_30 ec41470_3400_1_1912

@[reducible] noncomputable def ec41470_3400_1_1914 :
    Nat :=
  ec41470_3400_1_30 ec41470_3400_1_1911

@[reducible] noncomputable def ec41470_3400_1_1915 :
    Nat :=
  Nat.add ec41470_3400_1_1471 ec41470_3400_1_1701

@[reducible] noncomputable def ec41470_3400_1_1916 :
    Nat :=
  Nat.add ec41470_3400_1_1598 ec41470_3400_1_1560

@[reducible] noncomputable def ec41470_3400_1_1917 :
    Nat :=
  ec41470_3400_1_30 ec41470_3400_1_1915

@[reducible] noncomputable def ec41470_3400_1_1918 :
    Nat :=
  Nat.add ec41470_3400_1_1750 ec41470_3400_1_1408

@[reducible] noncomputable def ec41470_3400_1_1919 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → OAI.NumberTheory.ABC.Effective.Fold.Plan p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 976598022415821463316910285784542982988800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_552) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_552 (ec41470_3400_1_580 p) (ec41470_3400_1_1884 p r)

@[reducible] noncomputable def ec41470_3400_1_1920 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → OAI.NumberTheory.ABC.Effective.Fold.Plan p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1953196044831649394388800184242807518080000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1953196044831649394388800184242807518080000) ec41470_3400_1_558) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1953196044831649394388800184242807518080000) ec41470_3400_1_558 (ec41470_3400_1_580 p) (ec41470_3400_1_1883 p r)

@[reducible] noncomputable def ec41470_3400_1_1921 :
    Nat :=
  ec41470_3400_1_7 ec41470_3400_1_1918

@[reducible] noncomputable def ec41470_3400_1_1922 :
    Nat :=
  Nat.add ec41470_3400_1_1612 ec41470_3400_1_1568

@[reducible] noncomputable def ec41470_3400_1_1923 :
    Nat :=
  Nat.add ec41470_3400_1_1581 ec41470_3400_1_1599

@[reducible] noncomputable def ec41470_3400_1_1924 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → OAI.NumberTheory.ABC.Effective.Fold.Plan p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 19403257560140390905493542400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19403257560140390905493542400) ec41470_3400_1_593) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 19403257560140390905493542400) ec41470_3400_1_593 ec41470_3400_1_58 (ec41470_3400_1_1904 p r)

@[reducible] noncomputable def ec41470_3400_1_1925 :
    Nat :=
  Nat.add ec41470_3400_1_1764 ec41470_3400_1_1433

@[reducible] noncomputable def ec41470_3400_1_1926 :
    Nat :=
  Nat.add ec41470_3400_1_1644 ec41470_3400_1_1561

@[reducible] noncomputable def ec41470_3400_1_1927 :
    Nat :=
  ec41470_3400_1_30 ec41470_3400_1_1925

@[reducible] noncomputable def ec41470_3400_1_1928 :
    Nat :=
  Nat.add ec41470_3400_1_1438 ec41470_3400_1_1771

@[reducible] noncomputable def ec41470_3400_1_1929 :
    Nat :=
  ec41470_3400_1_10 ec41470_3400_1_1928

@[reducible] noncomputable def ec41470_3400_1_1930 :
    Nat :=
  Nat.add ec41470_3400_1_1603 ec41470_3400_1_1621

@[reducible] noncomputable def ec41470_3400_1_1931 :
    Nat :=
  Nat.add ec41470_3400_1_1727 ec41470_3400_1_1512

@[reducible] noncomputable def ec41470_3400_1_1932 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → OAI.NumberTheory.ABC.Effective.Fold.Plan p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 976598022415821463316910285784542982988800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_578) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_578 ec41470_3400_1_58 (ec41470_3400_1_1919 p r)

@[reducible] noncomputable def ec41470_3400_1_1933 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → OAI.NumberTheory.ABC.Effective.Fold.Plan p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1953196044831649394388800184242807518080000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1953196044831649394388800184242807518080000) ec41470_3400_1_597) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1953196044831649394388800184242807518080000) ec41470_3400_1_597 ec41470_3400_1_58 (ec41470_3400_1_1920 p r)

@[reducible] noncomputable def ec41470_3400_1_1934 :
    Nat :=
  Nat.add ec41470_3400_1_1740 ec41470_3400_1_1526

@[reducible] noncomputable def ec41470_3400_1_1935 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → OAI.NumberTheory.ABC.Effective.Fold.Plan p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 19403257560140390905493542400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19403257560140390905493542400) ec41470_3400_1_608) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 19403257560140390905493542400) ec41470_3400_1_608 ec41470_3400_1_67 (ec41470_3400_1_1924 p r)

@[reducible] noncomputable def ec41470_3400_1_1936 :
    Nat :=
  Nat.add ec41470_3400_1_1749 ec41470_3400_1_1533

@[reducible] noncomputable def ec41470_3400_1_1938 :
    Nat :=
  Nat.add ec41470_3400_1_1684 ec41470_3400_1_1609

@[reducible] noncomputable def ec41470_3400_1_1940 :
    Nat :=
  Nat.add ec41470_3400_1_1775 ec41470_3400_1_1555

@[reducible] noncomputable def ec41470_3400_1_1941 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → OAI.NumberTheory.ABC.Effective.Fold.Plan p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 976598022415821463316910285784542982988800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_618) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_618 (ec41470_3400_1_506 p) (ec41470_3400_1_1932 p r)

@[reducible] noncomputable def ec41470_3400_1_1942 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → OAI.NumberTheory.ABC.Effective.Fold.Plan p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1953196044831649394388800184242807518080000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1953196044831649394388800184242807518080000) ec41470_3400_1_619) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1953196044831649394388800184242807518080000) ec41470_3400_1_619 (ec41470_3400_1_506 p) (ec41470_3400_1_1933 p r)

@[reducible] noncomputable def ec41470_3400_1_1943 :
    Nat :=
  Nat.add ec41470_3400_1_1622 ec41470_3400_1_1721

@[reducible] noncomputable def ec41470_3400_1_1944 :
    Nat :=
  Nat.add ec41470_3400_1_1697 ec41470_3400_1_1659

@[reducible] noncomputable def ec41470_3400_1_1945 :
    Nat :=
  Nat.add ec41470_3400_1_1707 ec41470_3400_1_1647

@[reducible] noncomputable def ec41470_3400_1_1946 :
    Nat :=
  Nat.add ec41470_3400_1_1582 ec41470_3400_1_1763

@[reducible] noncomputable def ec41470_3400_1_1947 :
    Nat :=
  Nat.add ec41470_3400_1_1623 ec41470_3400_1_1739

@[reducible] noncomputable def ec41470_3400_1_1948 :
    Nat :=
  Nat.add ec41470_3400_1_1613 ec41470_3400_1_1751

@[reducible] noncomputable def ec41470_3400_1_1949 :
    Nat :=
  Nat.add ec41470_3400_1_1703 ec41470_3400_1_1666

@[reducible] noncomputable def ec41470_3400_1_1950 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → OAI.NumberTheory.ABC.Effective.Fold.Plan p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 19403257560140390905493542400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19403257560140390905493542400) ec41470_3400_1_649) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 19403257560140390905493542400) ec41470_3400_1_649 (ec41470_3400_1_506 p) (ec41470_3400_1_1935 p r)

@[reducible] noncomputable def ec41470_3400_1_1951 :
    Nat :=
  Nat.add ec41470_3400_1_1738 ec41470_3400_1_1645

@[reducible] noncomputable def ec41470_3400_1_1952 :
    Nat :=
  Nat.add ec41470_3400_1_1681 ec41470_3400_1_1717

@[reducible] noncomputable def ec41470_3400_1_1953 :
    Nat :=
  Nat.add ec41470_3400_1_1634 ec41470_3400_1_1755

@[reducible] noncomputable def ec41470_3400_1_1954 :
    Nat :=
  Nat.add ec41470_3400_1_1732 ec41470_3400_1_1676

@[reducible] noncomputable def ec41470_3400_1_1955 :
    Nat :=
  Nat.add ec41470_3400_1_1720 ec41470_3400_1_1688

@[reducible] noncomputable def ec41470_3400_1_1956 :
    Nat :=
  Nat.add ec41470_3400_1_1692 ec41470_3400_1_1716

@[reducible] noncomputable def ec41470_3400_1_1957 :
    Nat :=
  Nat.add ec41470_3400_1_1719 ec41470_3400_1_1700

@[reducible] noncomputable def ec41470_3400_1_1958 :
    Nat :=
  Nat.add ec41470_3400_1_1728 ec41470_3400_1_1693

@[reducible] noncomputable def ec41470_3400_1_1959 :
    Nat :=
  Nat.add ec41470_3400_1_1632 ec41470_3400_1_1776

@[reducible] noncomputable def ec41470_3400_1_1962 :
    Nat :=
  Nat.add ec41470_3400_1_1783 ec41470_3400_1_1627

@[reducible] noncomputable def ec41470_3400_1_1963 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → OAI.NumberTheory.ABC.Effective.Fold.Plan p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1953196044831649394388800184242807518080000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1953196044831649394388800184242807518080000) ec41470_3400_1_642) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1953196044831649394388800184242807518080000) ec41470_3400_1_642 (ec41470_3400_1_437 p) (ec41470_3400_1_1942 p r)

@[reducible] noncomputable def ec41470_3400_1_1964 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → OAI.NumberTheory.ABC.Effective.Fold.Plan p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 976598022415821463316910285784542982988800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_646) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_646 (ec41470_3400_1_437 p) (ec41470_3400_1_1941 p r)

@[reducible] noncomputable def ec41470_3400_1_1965 :
    Nat :=
  Nat.add ec41470_3400_1_1744 ec41470_3400_1_1715

@[reducible] noncomputable def ec41470_3400_1_1966 :
    Nat :=
  Nat.add ec41470_3400_1_1594 ec41470_3400_1_1821

@[reducible] noncomputable def ec41470_3400_1_1967 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → OAI.NumberTheory.ABC.Effective.Fold.Plan p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 19403257560140390905493542400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19403257560140390905493542400) ec41470_3400_1_666) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 19403257560140390905493542400) ec41470_3400_1_666 (ec41470_3400_1_437 p) (ec41470_3400_1_1950 p r)

@[reducible] noncomputable def ec41470_3400_1_1969 :
    Nat :=
  Nat.add ec41470_3400_1_1699 ec41470_3400_1_1785

@[reducible] noncomputable def ec41470_3400_1_1970 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → OAI.NumberTheory.ABC.Effective.Fold.Plan p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 976598022415821463316910285784542982988800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_679) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_679 (ec41470_3400_1_48 p r) (ec41470_3400_1_1964 p r)

@[reducible] noncomputable def ec41470_3400_1_1972 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → OAI.NumberTheory.ABC.Effective.Fold.Plan p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1953196044831649394388800184242807518080000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1953196044831649394388800184242807518080000) ec41470_3400_1_664) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1953196044831649394388800184242807518080000) ec41470_3400_1_664 (ec41470_3400_1_511 p) (ec41470_3400_1_1963 p r)

@[reducible] noncomputable def ec41470_3400_1_1973 :
    Nat :=
  Nat.add ec41470_3400_1_1803 ec41470_3400_1_1760

@[reducible] noncomputable def ec41470_3400_1_1974 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → OAI.NumberTheory.ABC.Effective.Fold.Plan p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 19403257560140390905493542400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19403257560140390905493542400) ec41470_3400_1_688) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 19403257560140390905493542400) ec41470_3400_1_688 (ec41470_3400_1_511 p) (ec41470_3400_1_1967 p r)

@[reducible] noncomputable def ec41470_3400_1_1975 :
    Nat :=
  Nat.add ec41470_3400_1_1729 ec41470_3400_1_1863

@[reducible] noncomputable def ec41470_3400_1_1976 :
    Nat :=
  Nat.add ec41470_3400_1_1731 ec41470_3400_1_1866

@[reducible] noncomputable def ec41470_3400_1_1977 :
    Nat :=
  Nat.add ec41470_3400_1_1583 ec41470_3400_1_1916

@[reducible] noncomputable def ec41470_3400_1_1978 :
    Nat :=
  Nat.add ec41470_3400_1_1733 ec41470_3400_1_1865

@[reducible] noncomputable def ec41470_3400_1_1979 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → OAI.NumberTheory.ABC.Effective.Fold.Plan p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 976598022415821463316910285784542982988800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_696) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_696 (ec41470_3400_1_683 p) (ec41470_3400_1_1970 p r)

@[reducible] noncomputable def ec41470_3400_1_1980 :
    Nat :=
  Nat.add ec41470_3400_1_1595 ec41470_3400_1_1922

@[reducible] noncomputable def ec41470_3400_1_1981 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → OAI.NumberTheory.ABC.Effective.Fold.Plan p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 19403257560140390905493542400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19403257560140390905493542400) ec41470_3400_1_705) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 19403257560140390905493542400) ec41470_3400_1_705 (ec41470_3400_1_48 p r) (ec41470_3400_1_1974 p r)

@[reducible] noncomputable def ec41470_3400_1_1982 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → OAI.NumberTheory.ABC.Effective.Fold.Plan p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1953196044831649394388800184242807518080000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1953196044831649394388800184242807518080000) ec41470_3400_1_689) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1953196044831649394388800184242807518080000) ec41470_3400_1_689 (ec41470_3400_1_683 p) (ec41470_3400_1_1972 p r)

@[reducible] noncomputable def ec41470_3400_1_1983 :
    Nat :=
  Nat.add ec41470_3400_1_1757 ec41470_3400_1_1885

@[reducible] noncomputable def ec41470_3400_1_1984 :
    Nat :=
  Nat.add ec41470_3400_1_1633 ec41470_3400_1_1931

@[reducible] noncomputable def ec41470_3400_1_1985 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → OAI.NumberTheory.ABC.Effective.Fold.Plan p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1953196044831649394388800184242807518080000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1953196044831649394388800184242807518080000) ec41470_3400_1_712) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1953196044831649394388800184242807518080000) ec41470_3400_1_712 (ec41470_3400_1_48 p r) (ec41470_3400_1_1982 p r)

@[reducible] noncomputable def ec41470_3400_1_1986 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → OAI.NumberTheory.ABC.Effective.Fold.Plan p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 976598022415821463316910285784542982988800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_721) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_721 (ec41470_3400_1_546 p) (ec41470_3400_1_1979 p r)

@[reducible] noncomputable def ec41470_3400_1_1987 :
    Nat :=
  Nat.add ec41470_3400_1_1774 ec41470_3400_1_1889

@[reducible] noncomputable def ec41470_3400_1_1988 :
    Nat :=
  Nat.add ec41470_3400_1_1509 ec41470_3400_1_1952

@[reducible] noncomputable def ec41470_3400_1_1989 :
    Nat :=
  Nat.add ec41470_3400_1_1767 ec41470_3400_1_1905

@[reducible] noncomputable def ec41470_3400_1_1990 :
    Nat :=
  Nat.add ec41470_3400_1_1646 ec41470_3400_1_1934

@[reducible] noncomputable def ec41470_3400_1_1991 :
    Nat :=
  Nat.add ec41470_3400_1_1513 ec41470_3400_1_1955

@[reducible] noncomputable def ec41470_3400_1_1992 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → OAI.NumberTheory.ABC.Effective.Fold.Plan p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 19403257560140390905493542400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19403257560140390905493542400) ec41470_3400_1_732) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 19403257560140390905493542400) ec41470_3400_1_732 (ec41470_3400_1_683 p) (ec41470_3400_1_1981 p r)

@[reducible] noncomputable def ec41470_3400_1_1993 :
    Nat :=
  Nat.add ec41470_3400_1_1778 ec41470_3400_1_1913

@[reducible] noncomputable def ec41470_3400_1_1994 :
    Nat :=
  Nat.add ec41470_3400_1_1662 ec41470_3400_1_1936

@[reducible] noncomputable def ec41470_3400_1_1995 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → OAI.NumberTheory.ABC.Effective.Fold.Plan p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 976598022415821463316910285784542982988800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_733) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_733 (ec41470_3400_1_186 p) (ec41470_3400_1_1986 p r)

@[reducible] noncomputable def ec41470_3400_1_1996 :
    Nat :=
  Nat.add ec41470_3400_1_1529 ec41470_3400_1_1965

@[reducible] noncomputable def ec41470_3400_1_1997 :
    Nat :=
  Nat.add ec41470_3400_1_1618 ec41470_3400_1_1944

@[reducible] noncomputable def ec41470_3400_1_1998 :
    Nat :=
  Nat.add ec41470_3400_1_1614 ec41470_3400_1_1945

@[reducible] noncomputable def ec41470_3400_1_1999 :
    Nat :=
  Nat.add ec41470_3400_1_1781 ec41470_3400_1_1923

@[reducible] noncomputable def ec41470_3400_1_2000 :
    Nat :=
  Nat.add ec41470_3400_1_1818 ec41470_3400_1_1909

@[reducible] noncomputable def ec41470_3400_1_2001 :
    Nat :=
  Nat.add ec41470_3400_1_1896 ec41470_3400_1_1868

@[reducible] noncomputable def ec41470_3400_1_2002 :
    Nat :=
  Nat.add ec41470_3400_1_1628 ec41470_3400_1_1954

@[reducible] noncomputable def ec41470_3400_1_2003 :
    Nat :=
  Nat.add ec41470_3400_1_1853 ec41470_3400_1_1917

@[reducible] noncomputable def ec41470_3400_1_2004 :
    Nat :=
  Nat.add ec41470_3400_1_1899 ec41470_3400_1_1872

@[reducible] noncomputable def ec41470_3400_1_2005 :
    Nat :=
  Nat.add ec41470_3400_1_1683 ec41470_3400_1_1948

@[reducible] noncomputable def ec41470_3400_1_2006 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → OAI.NumberTheory.ABC.Effective.Fold.Plan p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1953196044831649394388800184242807518080000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1953196044831649394388800184242807518080000) ec41470_3400_1_734) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1953196044831649394388800184242807518080000) ec41470_3400_1_734 (ec41470_3400_1_829 p) (ec41470_3400_1_1985 p r)

@[reducible] noncomputable def ec41470_3400_1_2007 :
    Nat :=
  Nat.add ec41470_3400_1_1809 ec41470_3400_1_1930

@[reducible] noncomputable def ec41470_3400_1_2008 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → OAI.NumberTheory.ABC.Effective.Fold.Plan p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 19403257560140390905493542400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19403257560140390905493542400) ec41470_3400_1_759) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 19403257560140390905493542400) ec41470_3400_1_759 (ec41470_3400_1_546 p) (ec41470_3400_1_1992 p r)

@[reducible] noncomputable def ec41470_3400_1_2009 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → OAI.NumberTheory.ABC.Effective.Fold.Plan p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 976598022415821463316910285784542982988800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_773) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_773 (ec41470_3400_1_211 p) (ec41470_3400_1_1995 p r)

@[reducible] noncomputable def ec41470_3400_1_2010 :
    Nat :=
  Nat.add ec41470_3400_1_1675 ec41470_3400_1_1956

@[reducible] noncomputable def ec41470_3400_1_2011 :
    Nat :=
  Nat.add ec41470_3400_1_1861 ec41470_3400_1_1921

@[reducible] noncomputable def ec41470_3400_1_2012 :
    Nat :=
  Nat.add ec41470_3400_1_1908 ec41470_3400_1_1882

@[reducible] noncomputable def ec41470_3400_1_2013 :
    Nat :=
  Nat.add ec41470_3400_1_1895 ec41470_3400_1_1894

@[reducible] noncomputable def ec41470_3400_1_2014 :
    Nat :=
  Nat.add ec41470_3400_1_1718 ec41470_3400_1_1951

@[reducible] noncomputable def ec41470_3400_1_2015 :
    Nat :=
  Nat.add ec41470_3400_1_1597 ec41470_3400_1_1969

@[reducible] noncomputable def ec41470_3400_1_2016 :
    Nat :=
  Nat.add ec41470_3400_1_1874 ec41470_3400_1_1927

@[reducible] noncomputable def ec41470_3400_1_2018 :
    Nat :=
  Nat.add ec41470_3400_1_1746 ec41470_3400_1_1957

@[reducible] noncomputable def ec41470_3400_1_2019 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → OAI.NumberTheory.ABC.Effective.Fold.Plan p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 19403257560140390905493542400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19403257560140390905493542400) ec41470_3400_1_779) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 19403257560140390905493542400) ec41470_3400_1_779 (ec41470_3400_1_186 p) (ec41470_3400_1_2008 p r)

@[reducible] noncomputable def ec41470_3400_1_2020 :
    Nat :=
  Nat.add ec41470_3400_1_1786 ec41470_3400_1_1946

@[reducible] noncomputable def ec41470_3400_1_2021 :
    Nat :=
  Nat.add ec41470_3400_1_1929 ec41470_3400_1_1879

@[reducible] noncomputable def ec41470_3400_1_2022 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → OAI.NumberTheory.ABC.Effective.Fold.Plan p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 976598022415821463316910285784542982988800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_780) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_780 (ec41470_3400_1_212 p) (ec41470_3400_1_2009 p r)

@[reducible] noncomputable def ec41470_3400_1_2023 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → OAI.NumberTheory.ABC.Effective.Fold.Plan p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1953196044831649394388800184242807518080000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1953196044831649394388800184242807518080000) ec41470_3400_1_764) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1953196044831649394388800184242807518080000) ec41470_3400_1_764 (ec41470_3400_1_546 p) (ec41470_3400_1_2006 p r)

@[reducible] noncomputable def ec41470_3400_1_2024 :
    Nat :=
  Nat.add ec41470_3400_1_1611 ec41470_3400_1_1975

@[reducible] noncomputable def ec41470_3400_1_2025 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → OAI.NumberTheory.ABC.Effective.Fold.Plan p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 19403257560140390905493542400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19403257560140390905493542400) ec41470_3400_1_795) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 19403257560140390905493542400) ec41470_3400_1_795 (ec41470_3400_1_211 p) (ec41470_3400_1_2019 p r)

@[reducible] noncomputable def ec41470_3400_1_2026 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → OAI.NumberTheory.ABC.Effective.Fold.Plan p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 976598022415821463316910285784542982988800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_799) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_799 ec41470_3400_1_73 (ec41470_3400_1_2022 p r)

@[reducible] noncomputable def ec41470_3400_1_2027 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → OAI.NumberTheory.ABC.Effective.Fold.Plan p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1953196044831649394388800184242807518080000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1953196044831649394388800184242807518080000) ec41470_3400_1_783) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1953196044831649394388800184242807518080000) ec41470_3400_1_783 (ec41470_3400_1_186 p) (ec41470_3400_1_2023 p r)

@[reducible] noncomputable def ec41470_3400_1_2028 :
    Nat :=
  Nat.add ec41470_3400_1_1897 ec41470_3400_1_1940

@[reducible] noncomputable def ec41470_3400_1_2030 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → OAI.NumberTheory.ABC.Effective.Fold.Plan p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 19403257560140390905493542400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19403257560140390905493542400) ec41470_3400_1_821) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 19403257560140390905493542400) ec41470_3400_1_821 (ec41470_3400_1_212 p) (ec41470_3400_1_2025 p r)

@[reducible] noncomputable def ec41470_3400_1_2031 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → OAI.NumberTheory.ABC.Effective.Fold.Plan p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 976598022415821463316910285784542982988800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_819) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_819 (ec41470_3400_1_112 p) (ec41470_3400_1_2026 p r)

@[reducible] noncomputable def ec41470_3400_1_2032 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → OAI.NumberTheory.ABC.Effective.Fold.Plan p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1953196044831649394388800184242807518080000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1953196044831649394388800184242807518080000) ec41470_3400_1_797) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1953196044831649394388800184242807518080000) ec41470_3400_1_797 (ec41470_3400_1_211 p) (ec41470_3400_1_2027 p r)

@[reducible] noncomputable def ec41470_3400_1_2034 :
    Nat :=
  Nat.add ec41470_3400_1_1867 ec41470_3400_1_1973

@[reducible] noncomputable def ec41470_3400_1_2035 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → OAI.NumberTheory.ABC.Effective.Fold.Plan p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 19403257560140390905493542400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19403257560140390905493542400) ec41470_3400_1_836) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 19403257560140390905493542400) ec41470_3400_1_836 ec41470_3400_1_73 (ec41470_3400_1_2030 p r)

@[reducible] noncomputable def ec41470_3400_1_2036 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → OAI.NumberTheory.ABC.Effective.Fold.Plan p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1953196044831649394388800184242807518080000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1953196044831649394388800184242807518080000) ec41470_3400_1_824) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1953196044831649394388800184242807518080000) ec41470_3400_1_824 (ec41470_3400_1_212 p) (ec41470_3400_1_2032 p r)

@[reducible] noncomputable def ec41470_3400_1_2037 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → OAI.NumberTheory.ABC.Effective.Fold.Plan p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 976598022415821463316910285784542982988800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_831) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_831 (ec41470_3400_1_557 p) (ec41470_3400_1_2031 p r)

@[reducible] noncomputable def ec41470_3400_1_2040 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → OAI.NumberTheory.ABC.Effective.Fold.Plan p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 19403257560140390905493542400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19403257560140390905493542400) ec41470_3400_1_847) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 19403257560140390905493542400) ec41470_3400_1_847 (ec41470_3400_1_112 p) (ec41470_3400_1_2035 p r)

@[reducible] noncomputable def ec41470_3400_1_2041 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → OAI.NumberTheory.ABC.Effective.Fold.Plan p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1953196044831649394388800184242807518080000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1953196044831649394388800184242807518080000) ec41470_3400_1_839) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1953196044831649394388800184242807518080000) ec41470_3400_1_839 ec41470_3400_1_73 (ec41470_3400_1_2036 p r)

@[reducible] noncomputable def ec41470_3400_1_2042 :
    Nat :=
  Nat.add ec41470_3400_1_1805 ec41470_3400_1_1989

@[reducible] noncomputable def ec41470_3400_1_2043 :
    Nat :=
  Nat.add ec41470_3400_1_1817 ec41470_3400_1_1988

@[reducible] noncomputable def ec41470_3400_1_2044 :
    Nat :=
  Nat.add ec41470_3400_1_1812 ec41470_3400_1_1993

@[reducible] noncomputable def ec41470_3400_1_2045 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → OAI.NumberTheory.ABC.Effective.Fold.Plan p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 976598022415821463316910285784542982988800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_841) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_841 (ec41470_3400_1_510 p) (ec41470_3400_1_2037 p r)

@[reducible] noncomputable def ec41470_3400_1_2046 :
    Nat :=
  Nat.add ec41470_3400_1_1851 ec41470_3400_1_1991

@[reducible] noncomputable def ec41470_3400_1_2047 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → OAI.NumberTheory.ABC.Effective.Fold.Plan p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1953196044831649394388800184242807518080000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1953196044831649394388800184242807518080000) ec41470_3400_1_843) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1953196044831649394388800184242807518080000) ec41470_3400_1_843 (ec41470_3400_1_112 p) (ec41470_3400_1_2041 p r)

@[reducible] noncomputable def ec41470_3400_1_2048 :
    Nat :=
  Nat.add ec41470_3400_1_1811 ec41470_3400_1_2003

@[reducible] noncomputable def ec41470_3400_1_2049 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → OAI.NumberTheory.ABC.Effective.Fold.Plan p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 19403257560140390905493542400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19403257560140390905493542400) ec41470_3400_1_853) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 19403257560140390905493542400) ec41470_3400_1_853 (ec41470_3400_1_557 p) (ec41470_3400_1_2040 p r)

@[reducible] noncomputable def ec41470_3400_1_2050 :
    Nat :=
  Nat.add ec41470_3400_1_1857 ec41470_3400_1_1996

@[reducible] noncomputable def ec41470_3400_1_2051 :
    Nat :=
  Nat.add ec41470_3400_1_1854 ec41470_3400_1_2000

@[reducible] noncomputable def ec41470_3400_1_2052 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → OAI.NumberTheory.ABC.Effective.Fold.Plan p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 976598022415821463316910285784542982988800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_854) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_854 (ec41470_3400_1_556 p) (ec41470_3400_1_2045 p r)

@[reducible] noncomputable def ec41470_3400_1_2053 :
    Nat :=
  Nat.add ec41470_3400_1_1887 ec41470_3400_1_1997

@[reducible] noncomputable def ec41470_3400_1_2054 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → OAI.NumberTheory.ABC.Effective.Fold.Plan p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1953196044831649394388800184242807518080000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1953196044831649394388800184242807518080000) ec41470_3400_1_852) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1953196044831649394388800184242807518080000) ec41470_3400_1_852 (ec41470_3400_1_557 p) (ec41470_3400_1_2047 p r)

@[reducible] noncomputable def ec41470_3400_1_2055 :
    Nat :=
  Nat.add ec41470_3400_1_1814 ec41470_3400_1_2021

@[reducible] noncomputable def ec41470_3400_1_2056 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → OAI.NumberTheory.ABC.Effective.Fold.Plan p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 19403257560140390905493542400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19403257560140390905493542400) ec41470_3400_1_866) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 19403257560140390905493542400) ec41470_3400_1_866 (ec41470_3400_1_510 p) (ec41470_3400_1_2049 p r)

@[reducible] noncomputable def ec41470_3400_1_2057 :
    Nat :=
  Nat.add ec41470_3400_1_1902 ec41470_3400_1_2004

@[reducible] noncomputable def ec41470_3400_1_2058 :
    Nat :=
  Nat.add ec41470_3400_1_1926 ec41470_3400_1_1999

@[reducible] noncomputable def ec41470_3400_1_2059 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → OAI.NumberTheory.ABC.Effective.Fold.Plan p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 976598022415821463316910285784542982988800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_865) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_865 (ec41470_3400_1_508 p) (ec41470_3400_1_2052 p r)

@[reducible] noncomputable def ec41470_3400_1_2060 :
    Nat :=
  Nat.add ec41470_3400_1_1943 ec41470_3400_1_1984

@[reducible] noncomputable def ec41470_3400_1_2061 :
    Nat :=
  Nat.add ec41470_3400_1_1910 ec41470_3400_1_2013

@[reducible] noncomputable def ec41470_3400_1_2062 :
    Nat :=
  Nat.add ec41470_3400_1_1914 ec41470_3400_1_2012

@[reducible] noncomputable def ec41470_3400_1_2063 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → OAI.NumberTheory.ABC.Effective.Fold.Plan p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 19403257560140390905493542400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19403257560140390905493542400) ec41470_3400_1_895) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 19403257560140390905493542400) ec41470_3400_1_895 (ec41470_3400_1_71 p) (ec41470_3400_1_2056 p r)

@[reducible] noncomputable def ec41470_3400_1_2064 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → OAI.NumberTheory.ABC.Effective.Fold.Plan p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1953196044831649394388800184242807518080000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1953196044831649394388800184242807518080000) ec41470_3400_1_868) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1953196044831649394388800184242807518080000) ec41470_3400_1_868 (ec41470_3400_1_510 p) (ec41470_3400_1_2054 p r)

@[reducible] noncomputable def ec41470_3400_1_2065 :
    Nat :=
  Nat.add ec41470_3400_1_1959 ec41470_3400_1_1983

@[reducible] noncomputable def ec41470_3400_1_2066 :
    Nat :=
  Nat.add ec41470_3400_1_1947 ec41470_3400_1_1990

@[reducible] noncomputable def ec41470_3400_1_2067 :
    Nat :=
  Nat.add ec41470_3400_1_1962 ec41470_3400_1_1987

@[reducible] noncomputable def ec41470_3400_1_2068 :
    Nat :=
  Nat.add ec41470_3400_1_1953 ec41470_3400_1_1994

@[reducible] noncomputable def ec41470_3400_1_2069 :
    Nat :=
  Nat.add ec41470_3400_1_1938 ec41470_3400_1_2005

@[reducible] noncomputable def ec41470_3400_1_2070 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → OAI.NumberTheory.ABC.Effective.Fold.Plan p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 976598022415821463316910285784542982988800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_894) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_894 (ec41470_3400_1_504 p) (ec41470_3400_1_2059 p r)

@[reducible] noncomputable def ec41470_3400_1_2071 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → OAI.NumberTheory.ABC.Effective.Fold.Plan p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1953196044831649394388800184242807518080000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1953196044831649394388800184242807518080000) ec41470_3400_1_901) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1953196044831649394388800184242807518080000) ec41470_3400_1_901 (ec41470_3400_1_556 p) (ec41470_3400_1_2064 p r)

@[reducible] noncomputable def ec41470_3400_1_2072 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → OAI.NumberTheory.ABC.Effective.Fold.Plan p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 19403257560140390905493542400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19403257560140390905493542400) ec41470_3400_1_909) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 19403257560140390905493542400) ec41470_3400_1_909 (ec41470_3400_1_883 p) (ec41470_3400_1_2063 p r)

@[reducible] noncomputable def ec41470_3400_1_2073 :
    Nat :=
  Nat.add ec41470_3400_1_1958 ec41470_3400_1_2010

@[reducible] noncomputable def ec41470_3400_1_2074 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → OAI.NumberTheory.ABC.Effective.Fold.Plan p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 976598022415821463316910285784542982988800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_912) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_912 (ec41470_3400_1_56 p) (ec41470_3400_1_2070 p r)

@[reducible] noncomputable def ec41470_3400_1_2077 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → OAI.NumberTheory.ABC.Effective.Fold.Plan p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1953196044831649394388800184242807518080000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1953196044831649394388800184242807518080000) ec41470_3400_1_914) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1953196044831649394388800184242807518080000) ec41470_3400_1_914 (ec41470_3400_1_508 p) (ec41470_3400_1_2071 p r)

@[reducible] noncomputable def ec41470_3400_1_2078 :
    Nat :=
  Nat.add ec41470_3400_1_1977 ec41470_3400_1_1998

@[reducible] noncomputable def ec41470_3400_1_2080 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → OAI.NumberTheory.ABC.Effective.Fold.Plan p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 19403257560140390905493542400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19403257560140390905493542400) ec41470_3400_1_919) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 19403257560140390905493542400) ec41470_3400_1_919 (ec41470_3400_1_548 p) (ec41470_3400_1_2072 p r)

@[reducible] noncomputable def ec41470_3400_1_2082 :
    Nat :=
  Nat.add ec41470_3400_1_1980 ec41470_3400_1_2002

@[reducible] noncomputable def ec41470_3400_1_2083 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → OAI.NumberTheory.ABC.Effective.Fold.Plan p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 976598022415821463316910285784542982988800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_918) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_918 (ec41470_3400_1_883 p) (ec41470_3400_1_2074 p r)

@[reducible] noncomputable def ec41470_3400_1_2086 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → OAI.NumberTheory.ABC.Effective.Fold.Plan p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1953196044831649394388800184242807518080000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1953196044831649394388800184242807518080000) ec41470_3400_1_917) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1953196044831649394388800184242807518080000) ec41470_3400_1_917 (ec41470_3400_1_504 p) (ec41470_3400_1_2077 p r)

@[reducible] noncomputable def ec41470_3400_1_2090 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → OAI.NumberTheory.ABC.Effective.Fold.Plan p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 976598022415821463316910285784542982988800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_928) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_928 (ec41470_3400_1_71 p) (ec41470_3400_1_2083 p r)

@[reducible] noncomputable def ec41470_3400_1_2092 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → OAI.NumberTheory.ABC.Effective.Fold.Plan p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1953196044831649394388800184242807518080000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1953196044831649394388800184242807518080000) ec41470_3400_1_923) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1953196044831649394388800184242807518080000) ec41470_3400_1_923 (ec41470_3400_1_56 p) (ec41470_3400_1_2086 p r)

@[reducible] noncomputable def ec41470_3400_1_2093 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → OAI.NumberTheory.ABC.Effective.Fold.Plan p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 19403257560140390905493542400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19403257560140390905493542400) ec41470_3400_1_925) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 19403257560140390905493542400) ec41470_3400_1_925 (ec41470_3400_1_1035 p) (ec41470_3400_1_2080 p r)

@[reducible] noncomputable def ec41470_3400_1_2098 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → OAI.NumberTheory.ABC.Effective.Fold.Plan p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 976598022415821463316910285784542982988800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_945) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_945 (ec41470_3400_1_548 p) (ec41470_3400_1_2090 p r)

@[reducible] noncomputable def ec41470_3400_1_2100 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → OAI.NumberTheory.ABC.Effective.Fold.Plan p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1953196044831649394388800184242807518080000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1953196044831649394388800184242807518080000) ec41470_3400_1_946) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1953196044831649394388800184242807518080000) ec41470_3400_1_946 (ec41470_3400_1_883 p) (ec41470_3400_1_2092 p r)

@[reducible] noncomputable def ec41470_3400_1_2101 :
    Nat :=
  Nat.add ec41470_3400_1_2018 ec41470_3400_1_2014

@[reducible] noncomputable def ec41470_3400_1_2105 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → OAI.NumberTheory.ABC.Effective.Fold.Plan p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 19403257560140390905493542400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19403257560140390905493542400) ec41470_3400_1_944) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 19403257560140390905493542400) ec41470_3400_1_944 (ec41470_3400_1_956 p) (ec41470_3400_1_2093 p r)

@[reducible] noncomputable def ec41470_3400_1_2106 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → OAI.NumberTheory.ABC.Effective.Fold.Plan p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1953196044831649394388800184242807518080000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1953196044831649394388800184242807518080000) ec41470_3400_1_952) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1953196044831649394388800184242807518080000) ec41470_3400_1_952 (ec41470_3400_1_71 p) (ec41470_3400_1_2100 p r)

@[reducible] noncomputable def ec41470_3400_1_2107 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → OAI.NumberTheory.ABC.Effective.Fold.Plan p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 976598022415821463316910285784542982988800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_949) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_949 (ec41470_3400_1_1035 p) (ec41470_3400_1_2098 p r)

@[reducible] noncomputable def ec41470_3400_1_2108 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → OAI.NumberTheory.ABC.Effective.Fold.Plan p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 19403257560140390905493542400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19403257560140390905493542400) ec41470_3400_1_951) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 19403257560140390905493542400) ec41470_3400_1_951 (ec41470_3400_1_187 p) (ec41470_3400_1_2105 p r)

@[reducible] noncomputable def ec41470_3400_1_2109 :
    Nat :=
  Nat.add ec41470_3400_1_1966 ec41470_3400_1_2055

@[reducible] noncomputable def ec41470_3400_1_2110 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → OAI.NumberTheory.ABC.Effective.Fold.Plan p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1953196044831649394388800184242807518080000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1953196044831649394388800184242807518080000) ec41470_3400_1_960) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1953196044831649394388800184242807518080000) ec41470_3400_1_960 (ec41470_3400_1_548 p) (ec41470_3400_1_2106 p r)

@[reducible] noncomputable def ec41470_3400_1_2111 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → OAI.NumberTheory.ABC.Effective.Fold.Plan p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 19403257560140390905493542400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19403257560140390905493542400) ec41470_3400_1_962) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 19403257560140390905493542400) ec41470_3400_1_962 (ec41470_3400_1_543 p) (ec41470_3400_1_2108 p r)

@[reducible] noncomputable def ec41470_3400_1_2112 :
    Nat :=
  Nat.add ec41470_3400_1_2044 ec41470_3400_1_2007

@[reducible] noncomputable def ec41470_3400_1_2113 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → OAI.NumberTheory.ABC.Effective.Fold.Plan p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 976598022415821463316910285784542982988800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_959) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_959 (ec41470_3400_1_956 p) (ec41470_3400_1_2107 p r)

@[reducible] noncomputable def ec41470_3400_1_2114 :
    Nat :=
  Nat.add ec41470_3400_1_2042 ec41470_3400_1_2020

@[reducible] noncomputable def ec41470_3400_1_2115 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → OAI.NumberTheory.ABC.Effective.Fold.Plan p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 19403257560140390905493542400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19403257560140390905493542400) ec41470_3400_1_970) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 19403257560140390905493542400) ec41470_3400_1_970 (ec41470_3400_1_180 p) (ec41470_3400_1_2111 p r)

@[reducible] noncomputable def ec41470_3400_1_2116 :
    Nat :=
  Nat.add ec41470_3400_1_2034 ec41470_3400_1_2028

@[reducible] noncomputable def ec41470_3400_1_2117 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → OAI.NumberTheory.ABC.Effective.Fold.Plan p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1953196044831649394388800184242807518080000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1953196044831649394388800184242807518080000) ec41470_3400_1_967) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1953196044831649394388800184242807518080000) ec41470_3400_1_967 (ec41470_3400_1_1035 p) (ec41470_3400_1_2110 p r)

@[reducible] noncomputable def ec41470_3400_1_2118 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → OAI.NumberTheory.ABC.Effective.Fold.Plan p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 976598022415821463316910285784542982988800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_973) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_973 (ec41470_3400_1_187 p) (ec41470_3400_1_2113 p r)

@[reducible] noncomputable def ec41470_3400_1_2119 :
    Nat :=
  Nat.add ec41470_3400_1_2015 ec41470_3400_1_2051

@[reducible] noncomputable def ec41470_3400_1_2120 :
    Nat :=
  Nat.add ec41470_3400_1_2024 ec41470_3400_1_2048

@[reducible] noncomputable def ec41470_3400_1_2121 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → OAI.NumberTheory.ABC.Effective.Fold.Plan p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 976598022415821463316910285784542982988800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_980) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_980 (ec41470_3400_1_115 p r) (ec41470_3400_1_2118 p r)

@[reducible] noncomputable def ec41470_3400_1_2122 :
    Nat :=
  Nat.add ec41470_3400_1_2011 ec41470_3400_1_2057

@[reducible] noncomputable def ec41470_3400_1_2123 :
    Nat :=
  Nat.add ec41470_3400_1_2001 ec41470_3400_1_2061

@[reducible] noncomputable def ec41470_3400_1_2124 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → OAI.NumberTheory.ABC.Effective.Fold.Plan p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 19403257560140390905493542400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19403257560140390905493542400) ec41470_3400_1_982) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 19403257560140390905493542400) ec41470_3400_1_982 (ec41470_3400_1_965 p) (ec41470_3400_1_2115 p r)

@[reducible] noncomputable def ec41470_3400_1_2125 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → OAI.NumberTheory.ABC.Effective.Fold.Plan p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1953196044831649394388800184242807518080000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1953196044831649394388800184242807518080000) ec41470_3400_1_978) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1953196044831649394388800184242807518080000) ec41470_3400_1_978 (ec41470_3400_1_956 p) (ec41470_3400_1_2117 p r)

@[reducible] noncomputable def ec41470_3400_1_2126 :
    Nat :=
  Nat.add ec41470_3400_1_2016 ec41470_3400_1_2062

@[reducible] noncomputable def ec41470_3400_1_2128 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → OAI.NumberTheory.ABC.Effective.Fold.Plan p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 976598022415821463316910285784542982988800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_993) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_993 (ec41470_3400_1_543 p) (ec41470_3400_1_2121 p r)

@[reducible] noncomputable def ec41470_3400_1_2129 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → OAI.NumberTheory.ABC.Effective.Fold.Plan p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1953196044831649394388800184242807518080000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1953196044831649394388800184242807518080000) ec41470_3400_1_994) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1953196044831649394388800184242807518080000) ec41470_3400_1_994 (ec41470_3400_1_187 p) (ec41470_3400_1_2125 p r)

@[reducible] noncomputable def ec41470_3400_1_2130 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → OAI.NumberTheory.ABC.Effective.Fold.Plan p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 976598022415821463316910285784542982988800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_1007) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_1007 (ec41470_3400_1_180 p) (ec41470_3400_1_2128 p r)

@[reducible] noncomputable def ec41470_3400_1_2131 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → OAI.NumberTheory.ABC.Effective.Fold.Plan p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 19403257560140390905493542400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19403257560140390905493542400) ec41470_3400_1_998) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 19403257560140390905493542400) ec41470_3400_1_998 (ec41470_3400_1_1226 p) (ec41470_3400_1_2124 p r)

@[reducible] noncomputable def ec41470_3400_1_2132 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → OAI.NumberTheory.ABC.Effective.Fold.Plan p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1953196044831649394388800184242807518080000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1953196044831649394388800184242807518080000) ec41470_3400_1_1008) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1953196044831649394388800184242807518080000) ec41470_3400_1_1008 (ec41470_3400_1_543 p) (ec41470_3400_1_2129 p r)

@[reducible] noncomputable def ec41470_3400_1_2135 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → OAI.NumberTheory.ABC.Effective.Fold.Plan p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 976598022415821463316910285784542982988800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_1027) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_1027 (ec41470_3400_1_814 p) (ec41470_3400_1_2130 p r)

@[reducible] noncomputable def ec41470_3400_1_2136 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → OAI.NumberTheory.ABC.Effective.Fold.Plan p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1953196044831649394388800184242807518080000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1953196044831649394388800184242807518080000) ec41470_3400_1_1026) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1953196044831649394388800184242807518080000) ec41470_3400_1_1026 (ec41470_3400_1_180 p) (ec41470_3400_1_2132 p r)

@[reducible] noncomputable def ec41470_3400_1_2137 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → OAI.NumberTheory.ABC.Effective.Fold.Plan p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 19403257560140390905493542400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19403257560140390905493542400) ec41470_3400_1_1006) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 19403257560140390905493542400) ec41470_3400_1_1006 (ec41470_3400_1_804 p) (ec41470_3400_1_2131 p r)

@[reducible] noncomputable def ec41470_3400_1_2138 :
    Nat :=
  Nat.add ec41470_3400_1_2043 ec41470_3400_1_2069

@[reducible] noncomputable def ec41470_3400_1_2140 :
    Nat :=
  Nat.add ec41470_3400_1_2058 ec41470_3400_1_2053

@[reducible] noncomputable def ec41470_3400_1_2141 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → OAI.NumberTheory.ABC.Effective.Fold.Plan p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 19403257560140390905493542400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19403257560140390905493542400) ec41470_3400_1_1028) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 19403257560140390905493542400) ec41470_3400_1_1028 (ec41470_3400_1_634 p) (ec41470_3400_1_2137 p r)

@[reducible] noncomputable def ec41470_3400_1_2142 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → OAI.NumberTheory.ABC.Effective.Fold.Plan p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1953196044831649394388800184242807518080000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1953196044831649394388800184242807518080000) ec41470_3400_1_1041) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1953196044831649394388800184242807518080000) ec41470_3400_1_1041 (ec41470_3400_1_814 p) (ec41470_3400_1_2136 p r)

@[reducible] noncomputable def ec41470_3400_1_2143 :
    Nat :=
  Nat.add ec41470_3400_1_2046 ec41470_3400_1_2073

@[reducible] noncomputable def ec41470_3400_1_2144 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → OAI.NumberTheory.ABC.Effective.Fold.Plan p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 976598022415821463316910285784542982988800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_1040) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_1040 (ec41470_3400_1_1226 p) (ec41470_3400_1_2135 p r)

@[reducible] noncomputable def ec41470_3400_1_2145 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → OAI.NumberTheory.ABC.Effective.Fold.Plan p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 19403257560140390905493542400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19403257560140390905493542400) ec41470_3400_1_1043) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 19403257560140390905493542400) ec41470_3400_1_1043 (ec41470_3400_1_284 p) (ec41470_3400_1_2141 p r)

@[reducible] noncomputable def ec41470_3400_1_2146 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → OAI.NumberTheory.ABC.Effective.Fold.Plan p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 976598022415821463316910285784542982988800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_1048) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_1048 (ec41470_3400_1_498 p) (ec41470_3400_1_2144 p r)

@[reducible] noncomputable def ec41470_3400_1_2147 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → OAI.NumberTheory.ABC.Effective.Fold.Plan p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 19403257560140390905493542400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19403257560140390905493542400) ec41470_3400_1_1051) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 19403257560140390905493542400) ec41470_3400_1_1051 (ec41470_3400_1_606 p r) (ec41470_3400_1_2145 p r)

@[reducible] noncomputable def ec41470_3400_1_2148 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → OAI.NumberTheory.ABC.Effective.Fold.Plan p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1953196044831649394388800184242807518080000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1953196044831649394388800184242807518080000) ec41470_3400_1_1052) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1953196044831649394388800184242807518080000) ec41470_3400_1_1052 (ec41470_3400_1_1226 p) (ec41470_3400_1_2142 p r)

@[reducible] noncomputable def ec41470_3400_1_2151 :
    Nat :=
  Nat.add ec41470_3400_1_2065 ec41470_3400_1_2078

@[reducible] noncomputable def ec41470_3400_1_2152 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → OAI.NumberTheory.ABC.Effective.Fold.Plan p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 976598022415821463316910285784542982988800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_1061) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_1061 (ec41470_3400_1_602 p r) (ec41470_3400_1_2146 p r)

@[reducible] noncomputable def ec41470_3400_1_2153 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → OAI.NumberTheory.ABC.Effective.Fold.Plan p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 19403257560140390905493542400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19403257560140390905493542400) ec41470_3400_1_1057) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 19403257560140390905493542400) ec41470_3400_1_1057 ec41470_3400_1_57 (ec41470_3400_1_2147 p r)

@[reducible] noncomputable def ec41470_3400_1_2154 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → OAI.NumberTheory.ABC.Effective.Fold.Plan p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1953196044831649394388800184242807518080000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1953196044831649394388800184242807518080000) ec41470_3400_1_1056) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1953196044831649394388800184242807518080000) ec41470_3400_1_1056 (ec41470_3400_1_498 p) (ec41470_3400_1_2148 p r)

@[reducible] noncomputable def ec41470_3400_1_2155 :
    Nat :=
  Nat.add ec41470_3400_1_2067 ec41470_3400_1_2082

@[reducible] noncomputable def ec41470_3400_1_2156 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → OAI.NumberTheory.ABC.Effective.Fold.Plan p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 976598022415821463316910285784542982988800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_1065) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_1065 ec41470_3400_1_57 (ec41470_3400_1_2152 p r)

@[reducible] noncomputable def ec41470_3400_1_2157 :
    Nat :=
  Nat.add ec41470_3400_1_2050 ec41470_3400_1_2101

@[reducible] noncomputable def ec41470_3400_1_2158 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → OAI.NumberTheory.ABC.Effective.Fold.Plan p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 19403257560140390905493542400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19403257560140390905493542400) ec41470_3400_1_1067) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 19403257560140390905493542400) ec41470_3400_1_1067 (ec41470_3400_1_447 p r) (ec41470_3400_1_2153 p r)

@[reducible] noncomputable def ec41470_3400_1_2159 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → OAI.NumberTheory.ABC.Effective.Fold.Plan p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1953196044831649394388800184242807518080000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1953196044831649394388800184242807518080000) ec41470_3400_1_1066) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1953196044831649394388800184242807518080000) ec41470_3400_1_1066 (ec41470_3400_1_602 p r) (ec41470_3400_1_2154 p r)

@[reducible] noncomputable def ec41470_3400_1_2160 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → OAI.NumberTheory.ABC.Effective.Fold.Plan p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 976598022415821463316910285784542982988800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_1075) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_1075 (ec41470_3400_1_445 p r) (ec41470_3400_1_2156 p r)

@[reducible] noncomputable def ec41470_3400_1_2168 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → OAI.NumberTheory.ABC.Effective.Fold.Plan p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 19403257560140390905493542400) ec41470_3400_1_1076 (ec41470_3400_1_2158 p r)

@[reducible] noncomputable def ec41470_3400_1_2182 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → OAI.NumberTheory.ABC.Effective.Fold.Plan p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1953196044831649394388800184242807518080000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1953196044831649394388800184242807518080000) ec41470_3400_1_1074) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1953196044831649394388800184242807518080000) ec41470_3400_1_1074 ec41470_3400_1_57 (ec41470_3400_1_2159 p r)

@[reducible] noncomputable def ec41470_3400_1_2185 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → OAI.NumberTheory.ABC.Effective.Fold.Plan p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_1084 (ec41470_3400_1_2160 p r)

@[reducible] noncomputable def ec41470_3400_1_2202 :
    Nat :=
  Nat.add ec41470_3400_1_2060 ec41470_3400_1_2109

@[reducible] noncomputable def ec41470_3400_1_2203 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → OAI.NumberTheory.ABC.Effective.Fold.Plan p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1953196044831649394388800184242807518080000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1953196044831649394388800184242807518080000) ec41470_3400_1_1085) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1953196044831649394388800184242807518080000) ec41470_3400_1_1085 (ec41470_3400_1_445 p r) (ec41470_3400_1_2182 p r)

@[reducible] noncomputable def ec41470_3400_1_2207 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → OAI.NumberTheory.ABC.Effective.Fold.Plan p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1953196044831649394388800184242807518080000) ec41470_3400_1_1095 (ec41470_3400_1_2203 p r)

@[reducible] noncomputable def ec41470_3400_1_2225 :
    Nat :=
  Nat.add ec41470_3400_1_2066 ec41470_3400_1_2119

@[reducible] noncomputable def ec41470_3400_1_2226 :
    Nat :=
  Nat.add ec41470_3400_1_2068 ec41470_3400_1_2120

@[reducible] noncomputable def ec41470_3400_1_2242 :
    Nat :=
  Nat.add ec41470_3400_1_2122 ec41470_3400_1_2114

@[reducible] noncomputable def ec41470_3400_1_2243 :
    Nat :=
  Nat.add ec41470_3400_1_2123 ec41470_3400_1_2116

@[reducible] noncomputable def ec41470_3400_1_2244 :
    Nat :=
  Nat.add ec41470_3400_1_2126 ec41470_3400_1_2112

@[reducible] noncomputable def ec41470_3400_1_2249 :
    Nat :=
  Nat.add ec41470_3400_1_2138 ec41470_3400_1_2140

@[reducible] noncomputable def ec41470_3400_1_2254 :
    Nat :=
  Nat.add ec41470_3400_1_2143 ec41470_3400_1_2151

@[reducible] noncomputable def ec41470_3400_1_2260 :
    Nat :=
  Nat.add ec41470_3400_1_2157 ec41470_3400_1_2155

@[reducible] noncomputable def ec41470_3400_1_2267 :
    Nat :=
  Nat.add ec41470_3400_1_2202 ec41470_3400_1_2243

@[reducible] noncomputable def ec41470_3400_1_2270 :
    Nat :=
  Nat.add ec41470_3400_1_2225 ec41470_3400_1_2242

@[reducible] noncomputable def ec41470_3400_1_2271 :
    Nat :=
  Nat.add ec41470_3400_1_2226 ec41470_3400_1_2244

@[reducible] noncomputable def ec41470_3400_1_2348 :
    Nat :=
  Nat.add ec41470_3400_1_2249 ec41470_3400_1_2267

@[reducible] noncomputable def ec41470_3400_1_2355 :
    Nat :=
  Nat.add ec41470_3400_1_2254 ec41470_3400_1_2270

@[reducible] noncomputable def ec41470_3400_1_2359 :
    Nat :=
  Nat.add ec41470_3400_1_2260 ec41470_3400_1_2271

@[reducible] noncomputable def ec41470_3400_1_3734 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → OAI.NumberTheory.ABC.Effective.Fold.Plan p → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_572 p r

@[reducible] noncomputable def ec41470_3400_1_3738 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → OAI.NumberTheory.ABC.Effective.Fold.Plan p → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_48 p r

@[reducible] noncomputable def ec41470_3400_1_3740 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → OAI.NumberTheory.ABC.Effective.Fold.Plan p → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_569 p r

@[reducible] noncomputable def ec41470_3400_1_3744 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → OAI.NumberTheory.ABC.Effective.Fold.Plan p → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_3738 p r

@[reducible] noncomputable def ec41470_3400_1g1_0 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) (nat_lit 1)

@[reducible] noncomputable def ec41470_3400_1g1_1 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4069718705985286480145332) (nat_lit 1)

@[reducible] noncomputable def ec41470_3400_1g1_2 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.ABC.Scale.S (OAI.NumberTheory.ABC.Effective.Params.σ p)

@[reducible] noncomputable def ec41470_3400_1g1_3 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1942344955693695750710223629815464132684800) (nat_lit 1)

@[reducible] noncomputable def ec41470_3400_1g1_9 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) (nat_lit 1)

@[reducible] noncomputable def ec41470_3400_1g1_10 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) (nat_lit 1)

@[reducible] noncomputable def ec41470_3400_1g1_11 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36) (nat_lit 1)

@[reducible] noncomputable def ec41470_3400_1g1_13 :
    OAI.NumberTheory.ABC.Effective.Params → Nat :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.ABC.Scale.n (OAI.NumberTheory.ABC.Effective.Params.σ p)

@[reducible] noncomputable def ec41470_3400_1g1_14 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 90886812) (nat_lit 1)

@[reducible] noncomputable def ec41470_3400_1g1_20 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) (nat_lit 1)

@[reducible] noncomputable def ec41470_3400_1g1_29 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → OAI.NumberTheory.ABC.Effective.Fold.Plan p → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ @OAI.NumberTheory.ABC.Effective.Fold.Plan.pad p r

@[reducible] noncomputable def ec41470_3400_1g1_31 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8403704860411175970884532) (nat_lit 1)

@[reducible] noncomputable def ec41470_3400_1g1_33 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7346224) (nat_lit 1)

@[reducible] noncomputable def ec41470_3400_1g1_37 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1382920) (nat_lit 1)

@[reducible] noncomputable def ec41470_3400_1g1_38 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) (nat_lit 1)

@[reducible] noncomputable def ec41470_3400_1g1_39 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) (nat_lit 1)

@[reducible] noncomputable def ec41470_3400_1g1_40 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 90874012) (nat_lit 1)

@[reducible] noncomputable def ec41470_3400_1g1_45 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 971172477846844641477622008570871290291200) (nat_lit 1)

@[reducible] noncomputable def ec41470_3400_1g1_46 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → OAI.NumberTheory.ABC.Effective.Fold.Plan p → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ @OAI.NumberTheory.ABC.Effective.Fold.Plan.hub p r

@[reducible] noncomputable def ec41470_3400_1g1_47 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) (nat_lit 1)

@[reducible] noncomputable def ec41470_3400_1g1_48 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17763960) (nat_lit 1)

@[reducible] noncomputable def ec41470_3400_1g1_63 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.ABC.Effective.Params.X p)

@[reducible] noncomputable def ec41470_3400_1g1_66 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → OAI.NumberTheory.ABC.Effective.Fold.Plan p → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ Real.exp (ec41470_3400_1g1_46 p r)

@[reducible] noncomputable def ec41470_3400_1g1_70 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4069718705985286480145332) ec41470_3400_1g1_1

@[reducible] noncomputable def ec41470_3400_1g1_71 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → OAI.NumberTheory.ABC.Effective.Fold.Plan p → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1g1_46 p r)

@[reducible] noncomputable def ec41470_3400_1g1_72 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17763960) ec41470_3400_1g1_48

@[reducible] noncomputable def ec41470_3400_1g1_74 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1942344955693695750710223629815464132684800) ec41470_3400_1g1_3

@[reducible] noncomputable def ec41470_3400_1g1_75 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) ec41470_3400_1g1_9 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) ec41470_3400_1g1_9) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) ec41470_3400_1g1_9

@[reducible] noncomputable def ec41470_3400_1g1_77 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_19 (OAI.NumberTheory.ABC.Effective.Params.k p)

@[reducible] noncomputable def ec41470_3400_1g1_78 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36) ec41470_3400_1g1_11

@[reducible] noncomputable def ec41470_3400_1g1_80 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_19 (OAI.NumberTheory.ABC.Effective.Params.T p)

@[reducible] noncomputable def ec41470_3400_1g1_81 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_19 (OAI.NumberTheory.ABC.Effective.Params.s p)

@[reducible] noncomputable def ec41470_3400_1g1_84 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_19 (OAI.NumberTheory.ABC.Effective.Params.q p)

@[reducible] noncomputable def ec41470_3400_1g1_85 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) ec41470_3400_1g1_39

@[reducible] noncomputable def ec41470_3400_1g1_87 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) ec41470_3400_1g1_20

@[reducible] noncomputable def ec41470_3400_1g1_91 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → OAI.NumberTheory.ABC.Effective.Fold.Plan p → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1g1_29 p r)

@[reducible] noncomputable def ec41470_3400_1g1_92 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7346224) ec41470_3400_1g1_33

@[reducible] noncomputable def ec41470_3400_1g1_94 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 90886812) ec41470_3400_1g1_14

@[reducible] noncomputable def ec41470_3400_1g1_95 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1382920) ec41470_3400_1g1_37

@[reducible] noncomputable def ec41470_3400_1g1_96 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 971172477846844641477622008570871290291200) ec41470_3400_1g1_45

@[reducible] noncomputable def ec41470_3400_1g1_97 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) ec41470_3400_1g1_38

@[reducible] noncomputable def ec41470_3400_1g1_98 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8403704860411175970884532) ec41470_3400_1g1_31

@[reducible] noncomputable def ec41470_3400_1g1_99 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1g1_2 p)

@[reducible] noncomputable def ec41470_3400_1g1_100 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) ec41470_3400_1g1_0

@[reducible] noncomputable def ec41470_3400_1g1_102 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 90874012) ec41470_3400_1g1_40

@[reducible] noncomputable def ec41470_3400_1g1_104 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) ec41470_3400_1g1_47

@[reducible] noncomputable def ec41470_3400_1g1_106 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) ec41470_3400_1g1_10

@[reducible] noncomputable def ec41470_3400_1g1_109 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) ec41470_3400_1g1_9

@[reducible] noncomputable def ec41470_3400_1g1_117 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1g1_85

@[reducible] noncomputable def ec41470_3400_1g1_118 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3400_1g1_78

@[reducible] noncomputable def ec41470_3400_1g1_119 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1g1_100

@[reducible] noncomputable def ec41470_3400_1g1_121 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 995) (ec41470_3400_1g1_63 p)

@[reducible] noncomputable def ec41470_3400_1g1_122 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_18 (ec41470_3400_1g1_2 p)

@[reducible] noncomputable def ec41470_3400_1g1_123 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3400_1g1_104

@[reducible] noncomputable def ec41470_3400_1g1_125 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1g1_78

@[reducible] noncomputable def ec41470_3400_1g1_126 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1g1_104

@[reducible] noncomputable def ec41470_3400_1g1_127 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → OAI.NumberTheory.ABC.Effective.Fold.Plan p → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1g1_66 p r)

@[reducible] noncomputable def ec41470_3400_1g1_135 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3400_1g1_100

@[reducible] noncomputable def ec41470_3400_1g1_136 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) (ec41470_3400_1g1_63 p)

@[reducible] noncomputable def ec41470_3400_1g1_137 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3400_1g1_85

@[reducible] noncomputable def ec41470_3400_1g1_138 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_3400_1g1_99 p)

@[reducible] noncomputable def ec41470_3400_1g1_140 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_19 (ec41470_3400_1g1_13 p)

@[reducible] noncomputable def ec41470_3400_1g1_141 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7346224) ec41470_3400_1g1_92

@[reducible] noncomputable def ec41470_3400_1g1_142 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1382920) ec41470_3400_1g1_95

@[reducible] noncomputable def ec41470_3400_1g1_145 :
    Nat :=
  ec41470_3400_1g1_135 (nat_lit 1)

@[reducible] noncomputable def ec41470_3400_1g1_146 :
    Nat :=
  ec41470_3400_1g1_117 (nat_lit 1)

@[reducible] noncomputable def ec41470_3400_1g1_147 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 90874012) ec41470_3400_1g1_102

@[reducible] noncomputable def ec41470_3400_1g1_148 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8403704860411175970884532) ec41470_3400_1g1_98

@[reducible] noncomputable def ec41470_3400_1g1_149 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1g1_81 p)

@[reducible] noncomputable def ec41470_3400_1g1_151 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 90886812) ec41470_3400_1g1_94

@[reducible] noncomputable def ec41470_3400_1g1_152 :
    Nat :=
  ec41470_3400_1g1_125 (nat_lit 1)

@[reducible] noncomputable def ec41470_3400_1g1_154 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) ec41470_3400_1g1_97

@[reducible] noncomputable def ec41470_3400_1g1_156 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17763960) ec41470_3400_1g1_72

@[reducible] noncomputable def ec41470_3400_1g1_158 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) ec41470_3400_1g1_106

@[reducible] noncomputable def ec41470_3400_1g1_159 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) ec41470_3400_1g1_109 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) ec41470_3400_1g1_109) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) ec41470_3400_1g1_109

@[reducible] noncomputable def ec41470_3400_1g1_161 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1g1_77 p)

@[reducible] noncomputable def ec41470_3400_1g1_162 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1g1_80 p)

@[reducible] noncomputable def ec41470_3400_1g1_163 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 971172477846844641477622008570871290291200) ec41470_3400_1g1_96

@[reducible] noncomputable def ec41470_3400_1g1_164 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1942344955693695750710223629815464132684800) ec41470_3400_1g1_74

@[reducible] noncomputable def ec41470_3400_1g1_165 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) ec41470_3400_1g1_109

@[reducible] noncomputable def ec41470_3400_1g1_166 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1g1_84 p)

@[reducible] noncomputable def ec41470_3400_1g1_168 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4069718705985286480145332) ec41470_3400_1g1_70

@[reducible] noncomputable def ec41470_3400_1g1_169 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) ec41470_3400_1g1_87

@[reducible] noncomputable def ec41470_3400_1g1_173 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1g1_140 p)

@[reducible] noncomputable def ec41470_3400_1g1_178 :
    OAI.NumberTheory.ABC.Effective.Params → Real → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_3400_1g1_166 p)

@[reducible] noncomputable def ec41470_3400_1g1_180 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1g1_122 p)

@[reducible] noncomputable def ec41470_3400_1g1_199 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) ec41470_3400_1g1_165 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec41470_3400_1g1_165

@[reducible] noncomputable def ec41470_3400_1g1_201 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8403704860411175970884532) ec41470_3400_1g1_148

@[reducible] noncomputable def ec41470_3400_1g1_202 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 214) (ec41470_3400_1g1_149 p)

@[reducible] noncomputable def ec41470_3400_1g1_207 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 90874012) ec41470_3400_1g1_147

@[reducible] noncomputable def ec41470_3400_1g1_208 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17763960) ec41470_3400_1g1_156

@[reducible] noncomputable def ec41470_3400_1g1_210 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) (ec41470_3400_1g1_161 p)

@[reducible] noncomputable def ec41470_3400_1g1_211 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1942344955693695750710223629815464132684800) ec41470_3400_1g1_164

@[reducible] noncomputable def ec41470_3400_1g1_213 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8403704860411175970884532) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8403704860411175970884532) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8403704860411175970884532) (nat_lit 1) ec41470_3400_1g1_56 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8403704860411175970884532))

@[reducible] noncomputable def ec41470_3400_1g1_214 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (ec41470_3400_1g1_149 p)

@[reducible] noncomputable def ec41470_3400_1g1_218 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 90886812) ec41470_3400_1g1_151

@[reducible] noncomputable def ec41470_3400_1g1_220 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4069718705985286480145332) ec41470_3400_1g1_168

@[reducible] noncomputable def ec41470_3400_1g1_222 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4069718705985286480145332) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4069718705985286480145332) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4069718705985286480145332) (nat_lit 1) ec41470_3400_1g1_56 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4069718705985286480145332))

@[reducible] noncomputable def ec41470_3400_1g1_228 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 971172477846844641477622008570871290291200) ec41470_3400_1g1_163

@[reducible] noncomputable def ec41470_3400_1g1_230 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1942344955693695750710223629815464132684800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1942344955693695750710223629815464132684800) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1942344955693695750710223629815464132684800) (nat_lit 1) ec41470_3400_1g1_60 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1942344955693695750710223629815464132684800))

@[reducible] noncomputable def ec41470_3400_1g1_231 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 300) (ec41470_3400_1g1_149 p)

@[reducible] noncomputable def ec41470_3400_1g1_232 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) ec41470_3400_1g1_158

@[reducible] noncomputable def ec41470_3400_1g1_234 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 971172477846844641477622008570871290291200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 971172477846844641477622008570871290291200) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 971172477846844641477622008570871290291200) (nat_lit 1) ec41470_3400_1g1_60 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 971172477846844641477622008570871290291200))

@[reducible] noncomputable def ec41470_3400_1g1_241 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (ec41470_3400_1g1_149 p)

@[reducible] noncomputable def ec41470_3400_1g1_249 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 971172477846844641477622008570871290291200) ec41470_3400_1g1_228

@[reducible] noncomputable def ec41470_3400_1g1_250 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) (nat_lit 1) ec41470_3400_1g1_124 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 503944))

@[reducible] noncomputable def ec41470_3400_1g1_253 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 90886812) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 90886812) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 90886812) (nat_lit 1) ec41470_3400_1g1_124 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 90886812))

@[reducible] noncomputable def ec41470_3400_1g1_255 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 90874012) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 90874012) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 90874012) (nat_lit 1) ec41470_3400_1g1_124 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 90874012))

@[reducible] noncomputable def ec41470_3400_1g1_259 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) (nat_lit 1) ec41470_3400_1g1_124 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1076))

@[reducible] noncomputable def ec41470_3400_1g1_262 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17763960) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17763960) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17763960) (nat_lit 1) ec41470_3400_1g1_124 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 17763960))

@[reducible] noncomputable def ec41470_3400_1g1_263 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 90874012) ec41470_3400_1g1_207

@[reducible] noncomputable def ec41470_3400_1g1_264 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1942344955693695750710223629815464132684800) ec41470_3400_1g1_211

@[reducible] noncomputable def ec41470_3400_1g1_265 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8403704860411175970884532) ec41470_3400_1g1_201

@[reducible] noncomputable def ec41470_3400_1g1_267 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4069718705985286480145332) ec41470_3400_1g1_220

@[reducible] noncomputable def ec41470_3400_1g1_269 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17874000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17874000) (nat_lit 1) ec41470_3400_1g1_124 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 17874000))

@[reducible] noncomputable def ec41470_3400_1g1_272 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) (nat_lit 1) ec41470_3400_1g1_124 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680))

@[reducible] noncomputable def ec41470_3400_1g1_276 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7346224) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7346224) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7346224) (nat_lit 1) ec41470_3400_1g1_124 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 7346224))

@[reducible] noncomputable def ec41470_3400_1g1_277 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1382920) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1382920) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1382920) (nat_lit 1) ec41470_3400_1g1_124 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1382920))

@[reducible] noncomputable def ec41470_3400_1g1_278 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) (nat_lit 1) ec41470_3400_1g1_124 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 25508))

@[reducible] noncomputable def ec41470_3400_1g1_279 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) (nat_lit 1) ec41470_3400_1g1_124 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004))

@[reducible] noncomputable def ec41470_3400_1g1_282 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36) (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 36) (nat_lit 1) (ec41470_3400_1g1_140 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 36))

@[reducible] noncomputable def ec41470_3400_1g1_283 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 90886812) ec41470_3400_1g1_218

@[reducible] noncomputable def ec41470_3400_1g1_289 :
    OAI.NumberTheory.ABC.Effective.Params → Real → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_153 (ec41470_3400_1g1_84 p)

@[reducible] noncomputable def ec41470_3400_1g1_304 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_3400_1g1_173 p) ec41470_3400_1g1_67

@[reducible] noncomputable def ec41470_3400_1g1_313 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8403704860411175970884532) ec41470_3400_1g1_265

@[reducible] noncomputable def ec41470_3400_1g1_316 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4069718705985286480145332) ec41470_3400_1g1_267

@[reducible] noncomputable def ec41470_3400_1g1_317 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 90874012) ec41470_3400_1g1_263

@[reducible] noncomputable def ec41470_3400_1g1_321 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → OAI.NumberTheory.ABC.Effective.Fold.Plan p → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_178 p (ec41470_3400_1g1_91 p r)

@[reducible] noncomputable def ec41470_3400_1g1_323 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 971172477846844641477622008570871290291200) ec41470_3400_1g1_249

@[reducible] noncomputable def ec41470_3400_1g1_325 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1942344955693695750710223629815464132684800) ec41470_3400_1g1_264

@[reducible] noncomputable def ec41470_3400_1g1_329 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 90886812) ec41470_3400_1g1_283

@[reducible] noncomputable def ec41470_3400_1g1_333 :
    OAI.NumberTheory.ABC.Effective.Params → Nat → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_291 (OAI.NumberTheory.ABC.Effective.Params.X p)

@[reducible] noncomputable def ec41470_3400_1g1_336 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4069718705985286480145332) ec41470_3400_1g1_316

@[reducible] noncomputable def ec41470_3400_1g1_340 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 971172477846844641477622008570871290291200) ec41470_3400_1g1_323

@[reducible] noncomputable def ec41470_3400_1g1_343 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1942344955693695750710223629815464132684800) ec41470_3400_1g1_325

@[reducible] noncomputable def ec41470_3400_1g1_347 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 90874012) ec41470_3400_1g1_317

@[reducible] noncomputable def ec41470_3400_1g1_349 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 90886812) ec41470_3400_1g1_329

@[reducible] noncomputable def ec41470_3400_1g1_353 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → OAI.NumberTheory.ABC.Effective.Fold.Plan p → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_289 p (ec41470_3400_1g1_29 p r)

@[reducible] noncomputable def ec41470_3400_1g1_355 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8403704860411175970884532) ec41470_3400_1g1_313

@[reducible] noncomputable def ec41470_3400_1g1_365 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 971172477846844641477622008570871290291200) ec41470_3400_1g1_340

@[reducible] noncomputable def ec41470_3400_1g1_366 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8403704860411175970884532) ec41470_3400_1g1_355

@[reducible] noncomputable def ec41470_3400_1g1_368 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 90886812) ec41470_3400_1g1_349

@[reducible] noncomputable def ec41470_3400_1g1_369 :
    OAI.NumberTheory.ABC.Effective.Params → Nat → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_291 (ec41470_3400_1g1_77 p)

@[reducible] noncomputable def ec41470_3400_1g1_371 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 90874012) ec41470_3400_1g1_347

@[reducible] noncomputable def ec41470_3400_1g1_372 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4069718705985286480145332) ec41470_3400_1g1_336

@[reducible] noncomputable def ec41470_3400_1g1_374 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1942344955693695750710223629815464132684800) ec41470_3400_1g1_343

@[reducible] noncomputable def ec41470_3400_1g1_376 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → OAI.NumberTheory.ABC.Effective.Fold.Plan p → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1g1_353 p r)

@[reducible] noncomputable def ec41470_3400_1g1_379 :
    OAI.NumberTheory.ABC.Effective.Params → Nat → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_291 (ec41470_3400_1g1_81 p)

@[reducible] noncomputable def ec41470_3400_1g1_381 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_337 (ec41470_3400_1g1_2 p)

@[reducible] noncomputable def ec41470_3400_1g1_382 :
    Real :=
  @OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))

@[reducible] noncomputable def ec41470_3400_1g1_384 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8403704860411175970884532) ec41470_3400_1g1_366

@[reducible] noncomputable def ec41470_3400_1g1_385 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_311 (ec41470_3400_1g1_122 p)

@[reducible] noncomputable def ec41470_3400_1g1_386 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1942344955693695750710223629815464132684800) ec41470_3400_1g1_374

@[reducible] noncomputable def ec41470_3400_1g1_387 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_333 p ec41470_3400_1g1_83

@[reducible] noncomputable def ec41470_3400_1g1_388 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4069718705985286480145332) ec41470_3400_1g1_372

@[reducible] noncomputable def ec41470_3400_1g1_389 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_333 p ec41470_3400_1g1_101

@[reducible] noncomputable def ec41470_3400_1g1_390 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 971172477846844641477622008570871290291200) ec41470_3400_1g1_365

@[reducible] noncomputable def ec41470_3400_1g1_392 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 90886812) ec41470_3400_1g1_368

@[reducible] noncomputable def ec41470_3400_1g1_395 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_333 p ec41470_3400_1g1_107

@[reducible] noncomputable def ec41470_3400_1g1_397 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_333 p ec41470_3400_1g1_89

@[reducible] noncomputable def ec41470_3400_1g1_399 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_333 p ec41470_3400_1g1_103

@[reducible] noncomputable def ec41470_3400_1g1_401 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 90874012) ec41470_3400_1g1_371

@[reducible] noncomputable def ec41470_3400_1g1_402 :
    OAI.NumberTheory.ABC.Effective.Params → Nat :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.k p) ec41470_3400_1g1_108

@[reducible] noncomputable def ec41470_3400_1g1_404 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1942344955693695750710223629815464132684800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1942344955693695750710223629815464132684800) ec41470_3400_1g1_3) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1942344955693695750710223629815464132684800) ec41470_3400_1g1_3 ec41470_3400_1g1_124 ec41470_3400_1g1_230

@[reducible] noncomputable def ec41470_3400_1g1_405 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 971172477846844641477622008570871290291200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 971172477846844641477622008570871290291200) ec41470_3400_1g1_45) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 971172477846844641477622008570871290291200) ec41470_3400_1g1_45 ec41470_3400_1g1_124 ec41470_3400_1g1_234

@[reducible] noncomputable def ec41470_3400_1g1_407 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) ec41470_3400_1g1_38) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) ec41470_3400_1g1_38 ec41470_3400_1g1_61 ec41470_3400_1g1_259

@[reducible] noncomputable def ec41470_3400_1g1_408 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) ec41470_3400_1g1_20) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) ec41470_3400_1g1_20 ec41470_3400_1g1_65 ec41470_3400_1g1_250

@[reducible] noncomputable def ec41470_3400_1g1_410 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 90874012) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 90874012) ec41470_3400_1g1_40) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 90874012) ec41470_3400_1g1_40 ec41470_3400_1g1_54 ec41470_3400_1g1_255

@[reducible] noncomputable def ec41470_3400_1g1_411 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1382920) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1382920) ec41470_3400_1g1_37) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1382920) ec41470_3400_1g1_37 ec41470_3400_1g1_54 ec41470_3400_1g1_277

@[reducible] noncomputable def ec41470_3400_1g1_412 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17874000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) ec41470_3400_1g1_10) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17874000) ec41470_3400_1g1_10 ec41470_3400_1g1_54 ec41470_3400_1g1_269

@[reducible] noncomputable def ec41470_3400_1g1_413 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8403704860411175970884532) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8403704860411175970884532) ec41470_3400_1g1_31) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8403704860411175970884532) ec41470_3400_1g1_31 ec41470_3400_1g1_124 ec41470_3400_1g1_213

@[reducible] noncomputable def ec41470_3400_1g1_414 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 90886812) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 90886812) ec41470_3400_1g1_14) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 90886812) ec41470_3400_1g1_14 ec41470_3400_1g1_54 ec41470_3400_1g1_253

@[reducible] noncomputable def ec41470_3400_1g1_415 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4069718705985286480145332) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4069718705985286480145332) ec41470_3400_1g1_1) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4069718705985286480145332) ec41470_3400_1g1_1 ec41470_3400_1g1_124 ec41470_3400_1g1_222

@[reducible] noncomputable def ec41470_3400_1g1_416 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 90886812) ec41470_3400_1g1_392

@[reducible] noncomputable def ec41470_3400_1g1_417 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1g1_387 p)

@[reducible] noncomputable def ec41470_3400_1g1_418 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4069718705985286480145332) ec41470_3400_1g1_388

@[reducible] noncomputable def ec41470_3400_1g1_419 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1942344955693695750710223629815464132684800) ec41470_3400_1g1_386

@[reducible] noncomputable def ec41470_3400_1g1_420 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec41470_3400_1g1_382

@[reducible] noncomputable def ec41470_3400_1g1_421 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 90874012) ec41470_3400_1g1_401

@[reducible] noncomputable def ec41470_3400_1g1_422 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 971172477846844641477622008570871290291200) ec41470_3400_1g1_390

@[reducible] noncomputable def ec41470_3400_1g1_423 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1g1_395 p)

@[reducible] noncomputable def ec41470_3400_1g1_425 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1g1_389 p)

@[reducible] noncomputable def ec41470_3400_1g1_426 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8403704860411175970884532) ec41470_3400_1g1_384

@[reducible] noncomputable def ec41470_3400_1g1_427 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1g1_397 p)

@[reducible] noncomputable def ec41470_3400_1g1_428 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1g1_385 p)

@[reducible] noncomputable def ec41470_3400_1g1_430 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_379 p ec41470_3400_1g1_105

@[reducible] noncomputable def ec41470_3400_1g1_431 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_19 (ec41470_3400_1g1_402 p)

@[reducible] noncomputable def ec41470_3400_1g1_432 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_379 p ec41470_3400_1g1_86

@[reducible] noncomputable def ec41470_3400_1g1_433 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_379 p ec41470_3400_1g1_82

@[reducible] noncomputable def ec41470_3400_1g1_434 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_369 p ec41470_3400_1g1_73

@[reducible] noncomputable def ec41470_3400_1g1_435 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_369 p ec41470_3400_1g1_108

@[reducible] noncomputable def ec41470_3400_1g1_436 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) ec41470_3400_1g1_9) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_75 (ec41470_3400_1g1_149 p) ec41470_3400_1g1_278

@[reducible] noncomputable def ec41470_3400_1g1_437 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8403704860411175970884532) ec41470_3400_1g1_426

@[reducible] noncomputable def ec41470_3400_1g1_438 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 90886812) ec41470_3400_1g1_416

@[reducible] noncomputable def ec41470_3400_1g1_440 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ Real.exp (ec41470_3400_1g1_434 p)

@[reducible] noncomputable def ec41470_3400_1g1_445 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4069718705985286480145332) ec41470_3400_1g1_418

@[reducible] noncomputable def ec41470_3400_1g1_446 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ Real.exp (ec41470_3400_1g1_432 p)

@[reducible] noncomputable def ec41470_3400_1g1_447 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1942344955693695750710223629815464132684800) ec41470_3400_1g1_419

@[reducible] noncomputable def ec41470_3400_1g1_450 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 971172477846844641477622008570871290291200) ec41470_3400_1g1_422

@[reducible] noncomputable def ec41470_3400_1g1_451 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 90874012) ec41470_3400_1g1_421

@[reducible] noncomputable def ec41470_3400_1g1_459 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3400_1g1_451

@[reducible] noncomputable def ec41470_3400_1g1_460 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1g1_430 p)

@[reducible] noncomputable def ec41470_3400_1g1_461 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1g1_431 p)

@[reducible] noncomputable def ec41470_3400_1g1_462 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1g1_451

@[reducible] noncomputable def ec41470_3400_1g1_463 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1g1_435 p)

@[reducible] noncomputable def ec41470_3400_1g1_464 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1g1_432 p)

@[reducible] noncomputable def ec41470_3400_1g1_465 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → OAI.NumberTheory.ABC.Effective.Fold.Plan p → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_3400_1g1_376 p r) (ec41470_3400_1g1_127 p r)

@[reducible] noncomputable def ec41470_3400_1g1_466 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1g1_434 p)

@[reducible] noncomputable def ec41470_3400_1g1_467 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1g1_433 p)

@[reducible] noncomputable def ec41470_3400_1g1_469 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_3400_1g1_467 p)

@[reducible] noncomputable def ec41470_3400_1g1_470 :
    Nat :=
  ec41470_3400_1g1_459 (nat_lit 1)

@[reducible] noncomputable def ec41470_3400_1g1_471 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4069718705985286480145332) ec41470_3400_1g1_445

@[reducible] noncomputable def ec41470_3400_1g1_473 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1g1_440 p)

@[reducible] noncomputable def ec41470_3400_1g1_474 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8403704860411175970884532) ec41470_3400_1g1_437

@[reducible] noncomputable def ec41470_3400_1g1_475 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_18 (ec41470_3400_1g1_433 p)

@[reducible] noncomputable def ec41470_3400_1g1_477 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 971172477846844641477622008570871290291200) ec41470_3400_1g1_450

@[reducible] noncomputable def ec41470_3400_1g1_478 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 90886812) ec41470_3400_1g1_438

@[reducible] noncomputable def ec41470_3400_1g1_479 :
    Nat :=
  ec41470_3400_1g1_462 (nat_lit 1)

@[reducible] noncomputable def ec41470_3400_1g1_480 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1g1_446 p)

@[reducible] noncomputable def ec41470_3400_1g1_481 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1942344955693695750710223629815464132684800) ec41470_3400_1g1_447

@[reducible] noncomputable def ec41470_3400_1g1_482 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec41470_3400_1g1_466 p)

@[reducible] noncomputable def ec41470_3400_1g1_483 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64) (ec41470_3400_1g1_464 p)

@[reducible] noncomputable def ec41470_3400_1g1_484 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1g1_478

@[reducible] noncomputable def ec41470_3400_1g1_485 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3400_1g1_478

@[reducible] noncomputable def ec41470_3400_1g1_486 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → OAI.NumberTheory.ABC.Effective.Fold.Plan p → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_153 (ec41470_3400_1g1_353 p r) (ec41470_3400_1g1_66 p r)

@[reducible] noncomputable def ec41470_3400_1g1_490 :
    Real → Real :=
  ec41470_3400_1g1_153 ec41470_3400_1g1_382

@[reducible] noncomputable def ec41470_3400_1g1_491 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec41470_3400_1g1_464 p)

@[reducible] noncomputable def ec41470_3400_1g1_492 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_3400_1g1_427 p) ec41470_3400_1g1_61

@[reducible] noncomputable def ec41470_3400_1g1_495 :
    Nat :=
  ec41470_3400_1g1_462 ec41470_3400_1g1_40

@[reducible] noncomputable def ec41470_3400_1g1_499 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1942344955693695750710223629815464132684800) ec41470_3400_1g1_481

@[reducible] noncomputable def ec41470_3400_1g1_500 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4069718705985286480145332) ec41470_3400_1g1_471

@[reducible] noncomputable def ec41470_3400_1g1_501 :
    Nat :=
  Nat.add (nat_lit 0) ec41470_3400_1g1_479

@[reducible] noncomputable def ec41470_3400_1g1_502 :
    Nat :=
  ec41470_3400_1g1_459 ec41470_3400_1g1_40

@[reducible] noncomputable def ec41470_3400_1g1_504 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1g1_475 p)

@[reducible] noncomputable def ec41470_3400_1g1_505 :
    Nat :=
  Nat.mul (nat_lit 69) ec41470_3400_1g1_470

@[reducible] noncomputable def ec41470_3400_1g1_506 :
    Nat :=
  ec41470_3400_1g1_485 (nat_lit 1)

@[reducible] noncomputable def ec41470_3400_1g1_507 :
    Nat :=
  ec41470_3400_1g1_484 (nat_lit 1)

@[reducible] noncomputable def ec41470_3400_1g1_509 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8403704860411175970884532) ec41470_3400_1g1_474

@[reducible] noncomputable def ec41470_3400_1g1_510 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 971172477846844641477622008570871290291200) ec41470_3400_1g1_477

@[reducible] noncomputable def ec41470_3400_1g1_513 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → OAI.NumberTheory.ABC.Effective.Fold.Plan p → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1g1_486 p r)

@[reducible] noncomputable def ec41470_3400_1g1_515 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_3400_1g1_460 p) ec41470_3400_1g1_61

@[reducible] noncomputable def ec41470_3400_1g1_516 :
    Nat :=
  ec41470_3400_1g1_485 ec41470_3400_1g1_14

@[reducible] noncomputable def ec41470_3400_1g1_517 :
    Nat :=
  ec41470_3400_1g1_484 ec41470_3400_1g1_14

@[reducible] noncomputable def ec41470_3400_1g1_519 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_3400_1g1_162 p) (ec41470_3400_1g1_417 p)

@[reducible] noncomputable def ec41470_3400_1g1_521 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1942344955693695750710223629815464132684800) ec41470_3400_1g1_499

@[reducible] noncomputable def ec41470_3400_1g1_522 :
    Nat :=
  ec41470_3400_1g1_459 ec41470_3400_1g1_102

@[reducible] noncomputable def ec41470_3400_1g1_523 :
    Nat :=
  Nat.mul (nat_lit 69) ec41470_3400_1g1_506

@[reducible] noncomputable def ec41470_3400_1g1_524 :
    Nat :=
  Nat.add (nat_lit 0) ec41470_3400_1g1_507

@[reducible] noncomputable def ec41470_3400_1g1_525 :
    Nat :=
  ec41470_3400_1g1_462 ec41470_3400_1g1_102

@[reducible] noncomputable def ec41470_3400_1g1_526 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4069718705985286480145332) ec41470_3400_1g1_500

@[reducible] noncomputable def ec41470_3400_1g1_528 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 971172477846844641477622008570871290291200) ec41470_3400_1g1_510

@[reducible] noncomputable def ec41470_3400_1g1_530 :
    OAI.NumberTheory.ABC.Effective.Params → Real → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_153 (ec41470_3400_1g1_435 p)

@[reducible] noncomputable def ec41470_3400_1g1_531 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8403704860411175970884532) ec41470_3400_1g1_509

@[reducible] noncomputable def ec41470_3400_1g1_535 :
    Nat :=
  ec41470_3400_1g1_43 ec41470_3400_1g1_501

@[reducible] noncomputable def ec41470_3400_1g1_539 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_153 (ec41470_3400_1g1_80 p) (ec41470_3400_1g1_387 p)

@[reducible] noncomputable def ec41470_3400_1g1_541 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_289 p (ec41470_3400_1g1_395 p)

@[reducible] noncomputable def ec41470_3400_1g1_542 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_289 p (ec41470_3400_1g1_389 p)

@[reducible] noncomputable def ec41470_3400_1g1_543 :
    Nat :=
  ec41470_3400_1g1_462 ec41470_3400_1g1_147

@[reducible] noncomputable def ec41470_3400_1g1_544 :
    Nat :=
  ec41470_3400_1g1_484 ec41470_3400_1g1_94

@[reducible] noncomputable def ec41470_3400_1g1_545 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4069718705985286480145332) ec41470_3400_1g1_526

@[reducible] noncomputable def ec41470_3400_1g1_546 :
    Nat :=
  ec41470_3400_1g1_485 ec41470_3400_1g1_94

@[reducible] noncomputable def ec41470_3400_1g1_549 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17874000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) ec41470_3400_1g1_106) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17874000) ec41470_3400_1g1_106 ec41470_3400_1g1_61 ec41470_3400_1g1_412

@[reducible] noncomputable def ec41470_3400_1g1_550 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1382920) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1382920) ec41470_3400_1g1_95) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1382920) ec41470_3400_1g1_95 ec41470_3400_1g1_65 ec41470_3400_1g1_411

@[reducible] noncomputable def ec41470_3400_1g1_551 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1942344955693695750710223629815464132684800) ec41470_3400_1g1_521

@[reducible] noncomputable def ec41470_3400_1g1_552 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_3400_1g1_432 p) ec41470_3400_1g1_177

@[reducible] noncomputable def ec41470_3400_1g1_553 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8403704860411175970884532) ec41470_3400_1g1_531

@[reducible] noncomputable def ec41470_3400_1g1_554 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 971172477846844641477622008570871290291200) ec41470_3400_1g1_528

@[reducible] noncomputable def ec41470_3400_1g1_555 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_3400_1g1_434 p) ec41470_3400_1g1_177

@[reducible] noncomputable def ec41470_3400_1g1_556 :
    Nat :=
  ec41470_3400_1g1_459 ec41470_3400_1g1_147

@[reducible] noncomputable def ec41470_3400_1g1_557 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_153 ec41470_3400_1g1_403 (ec41470_3400_1g1_140 p)

@[reducible] noncomputable def ec41470_3400_1g1_559 :
    Nat :=
  ec41470_3400_1g1_43 ec41470_3400_1g1_524

@[reducible] noncomputable def ec41470_3400_1g1_563 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1g1_542 p)

@[reducible] noncomputable def ec41470_3400_1g1_564 :
    Nat :=
  ec41470_3400_1g1_459 ec41470_3400_1g1_207

@[reducible] noncomputable def ec41470_3400_1g1_565 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → OAI.NumberTheory.ABC.Effective.Fold.Plan p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1942344955693695750710223629815464132684800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1942344955693695750710223629815464132684800) ec41470_3400_1g1_74) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1942344955693695750710223629815464132684800) ec41470_3400_1g1_74 (ec41470_3400_1g1_127 p r) ec41470_3400_1g1_404

@[reducible] noncomputable def ec41470_3400_1g1_566 :
    Nat :=
  ec41470_3400_1g1_484 ec41470_3400_1g1_151

@[reducible] noncomputable def ec41470_3400_1g1_567 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → OAI.NumberTheory.ABC.Effective.Fold.Plan p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 971172477846844641477622008570871290291200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 971172477846844641477622008570871290291200) ec41470_3400_1g1_96) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 971172477846844641477622008570871290291200) ec41470_3400_1g1_96 (ec41470_3400_1g1_127 p r) ec41470_3400_1g1_405

@[reducible] noncomputable def ec41470_3400_1g1_568 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8403704860411175970884532) ec41470_3400_1g1_553

@[reducible] noncomputable def ec41470_3400_1g1_569 :
    Nat :=
  ec41470_3400_1g1_462 ec41470_3400_1g1_207

@[reducible] noncomputable def ec41470_3400_1g1_570 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 971172477846844641477622008570871290291200) ec41470_3400_1g1_554

@[reducible] noncomputable def ec41470_3400_1g1_571 :
    Nat :=
  Nat.mul (nat_lit 10) ec41470_3400_1g1_556

@[reducible] noncomputable def ec41470_3400_1g1_572 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1g1_541 p)

@[reducible] noncomputable def ec41470_3400_1g1_573 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1942344955693695750710223629815464132684800) ec41470_3400_1g1_551

@[reducible] noncomputable def ec41470_3400_1g1_574 :
    Nat :=
  ec41470_3400_1g1_485 ec41470_3400_1g1_151

@[reducible] noncomputable def ec41470_3400_1g1_575 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4069718705985286480145332) ec41470_3400_1g1_545

@[reducible] noncomputable def ec41470_3400_1g1_576 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1g1_539 p)

@[reducible] noncomputable def ec41470_3400_1g1_578 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1g1_557 p)

@[reducible] noncomputable def ec41470_3400_1g1_582 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 971172477846844641477622008570871290291200) ec41470_3400_1g1_570

@[reducible] noncomputable def ec41470_3400_1g1_583 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4069718705985286480145332) ec41470_3400_1g1_575

@[reducible] noncomputable def ec41470_3400_1g1_584 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_18 (ec41470_3400_1g1_557 p)

@[reducible] noncomputable def ec41470_3400_1g1_586 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_3400_1g1_578 p)

@[reducible] noncomputable def ec41470_3400_1g1_587 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8403704860411175970884532) ec41470_3400_1g1_568

@[reducible] noncomputable def ec41470_3400_1g1_588 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1942344955693695750710223629815464132684800) ec41470_3400_1g1_573

@[reducible] noncomputable def ec41470_3400_1g1_589 :
    Nat :=
  ec41470_3400_1g1_462 ec41470_3400_1g1_263

@[reducible] noncomputable def ec41470_3400_1g1_590 :
    Nat :=
  ec41470_3400_1g1_459 ec41470_3400_1g1_263

@[reducible] noncomputable def ec41470_3400_1g1_591 :
    Nat :=
  Nat.mul (nat_lit 10) ec41470_3400_1g1_574

@[reducible] noncomputable def ec41470_3400_1g1_592 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_530 p ec41470_3400_1g1_124

@[reducible] noncomputable def ec41470_3400_1g1_593 :
    Nat :=
  ec41470_3400_1g1_485 ec41470_3400_1g1_218

@[reducible] noncomputable def ec41470_3400_1g1_596 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4069718705985286480145332) ec41470_3400_1g1_583

@[reducible] noncomputable def ec41470_3400_1g1_597 :
    Nat :=
  Nat.mul (nat_lit 594) ec41470_3400_1g1_590

@[reducible] noncomputable def ec41470_3400_1g1_598 :
    Nat :=
  Nat.mul (nat_lit 10) ec41470_3400_1g1_593

@[reducible] noncomputable def ec41470_3400_1g1_599 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 971172477846844641477622008570871290291200) ec41470_3400_1g1_582

@[reducible] noncomputable def ec41470_3400_1g1_601 :
    Nat :=
  ec41470_3400_1g1_484 ec41470_3400_1g1_283

@[reducible] noncomputable def ec41470_3400_1g1_602 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) ec41470_3400_1g1_47) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) ec41470_3400_1g1_47 ec41470_3400_1g1_420 ec41470_3400_1g1_272

@[reducible] noncomputable def ec41470_3400_1g1_603 :
    Nat :=
  Nat.mul (nat_lit 8) ec41470_3400_1g1_589

@[reducible] noncomputable def ec41470_3400_1g1_604 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8403704860411175970884532) ec41470_3400_1g1_587

@[reducible] noncomputable def ec41470_3400_1g1_605 :
    Nat :=
  ec41470_3400_1g1_462 ec41470_3400_1g1_317

@[reducible] noncomputable def ec41470_3400_1g1_606 :
    Nat :=
  ec41470_3400_1g1_459 ec41470_3400_1g1_317

@[reducible] noncomputable def ec41470_3400_1g1_607 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1g1_584 p)

@[reducible] noncomputable def ec41470_3400_1g1_608 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1942344955693695750710223629815464132684800) ec41470_3400_1g1_588

@[reducible] noncomputable def ec41470_3400_1g1_609 :
    Nat :=
  Nat.mul (nat_lit 100) ec41470_3400_1g1_589

@[reducible] noncomputable def ec41470_3400_1g1_610 :
    Nat :=
  ec41470_3400_1g1_485 ec41470_3400_1g1_283

@[reducible] noncomputable def ec41470_3400_1g1_612 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_311 (ec41470_3400_1g1_475 p)

@[reducible] noncomputable def ec41470_3400_1g1_615 :
    Nat :=
  ec41470_3400_1g1_485 ec41470_3400_1g1_329

@[reducible] noncomputable def ec41470_3400_1g1_616 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4069718705985286480145332) ec41470_3400_1g1_596

@[reducible] noncomputable def ec41470_3400_1g1_618 :
    Nat :=
  Nat.mul (nat_lit 256) ec41470_3400_1g1_605

@[reducible] noncomputable def ec41470_3400_1g1_619 :
    Nat :=
  ec41470_3400_1g1_459 ec41470_3400_1g1_347

@[reducible] noncomputable def ec41470_3400_1g1_620 :
    Nat :=
  ec41470_3400_1g1_462 ec41470_3400_1g1_347

@[reducible] noncomputable def ec41470_3400_1g1_621 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8403704860411175970884532) ec41470_3400_1g1_604

@[reducible] noncomputable def ec41470_3400_1g1_622 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 971172477846844641477622008570871290291200) ec41470_3400_1g1_599

@[reducible] noncomputable def ec41470_3400_1g1_623 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1942344955693695750710223629815464132684800) ec41470_3400_1g1_608

@[reducible] noncomputable def ec41470_3400_1g1_624 :
    Nat :=
  Nat.mul (nat_lit 10) ec41470_3400_1g1_606

@[reducible] noncomputable def ec41470_3400_1g1_625 :
    Nat :=
  ec41470_3400_1g1_484 ec41470_3400_1g1_329

@[reducible] noncomputable def ec41470_3400_1g1_628 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7346224) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7346224) ec41470_3400_1g1_33) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7346224) ec41470_3400_1g1_33 (ec41470_3400_1g1_464 p) ec41470_3400_1g1_276

@[reducible] noncomputable def ec41470_3400_1g1_629 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17763960) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17763960) ec41470_3400_1g1_48) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17763960) ec41470_3400_1g1_48 (ec41470_3400_1g1_464 p) ec41470_3400_1g1_262

@[reducible] noncomputable def ec41470_3400_1g1_630 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1382920) ec41470_3400_1g1_142 ec41470_3400_1g1_550

@[reducible] noncomputable def ec41470_3400_1g1_636 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 971172477846844641477622008570871290291200) ec41470_3400_1g1_622

@[reducible] noncomputable def ec41470_3400_1g1_637 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8403704860411175970884532) ec41470_3400_1g1_621

@[reducible] noncomputable def ec41470_3400_1g1_638 :
    Nat :=
  ec41470_3400_1g1_459 ec41470_3400_1g1_371

@[reducible] noncomputable def ec41470_3400_1g1_639 :
    Nat :=
  Nat.mul (nat_lit 100) ec41470_3400_1g1_625

@[reducible] noncomputable def ec41470_3400_1g1_640 :
    Nat :=
  ec41470_3400_1g1_485 ec41470_3400_1g1_349

@[reducible] noncomputable def ec41470_3400_1g1_641 :
    Nat :=
  Nat.mul (nat_lit 214) ec41470_3400_1g1_620

@[reducible] noncomputable def ec41470_3400_1g1_642 :
    Nat :=
  ec41470_3400_1g1_484 ec41470_3400_1g1_349

@[reducible] noncomputable def ec41470_3400_1g1_643 :
    Nat :=
  Nat.mul (nat_lit 8) ec41470_3400_1g1_625

@[reducible] noncomputable def ec41470_3400_1g1_644 :
    Nat :=
  ec41470_3400_1g1_462 ec41470_3400_1g1_371

@[reducible] noncomputable def ec41470_3400_1g1_646 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1942344955693695750710223629815464132684800) ec41470_3400_1g1_623

@[reducible] noncomputable def ec41470_3400_1g1_647 :
    Nat :=
  Nat.mul (nat_lit 300) ec41470_3400_1g1_619

@[reducible] noncomputable def ec41470_3400_1g1_648 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4069718705985286480145332) ec41470_3400_1g1_616

@[reducible] noncomputable def ec41470_3400_1g1_650 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8403704860411175970884532) ec41470_3400_1g1_637

@[reducible] noncomputable def ec41470_3400_1g1_651 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1942344955693695750710223629815464132684800) ec41470_3400_1g1_646

@[reducible] noncomputable def ec41470_3400_1g1_652 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 971172477846844641477622008570871290291200) ec41470_3400_1g1_636

@[reducible] noncomputable def ec41470_3400_1g1_653 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4069718705985286480145332) ec41470_3400_1g1_648

@[reducible] noncomputable def ec41470_3400_1g1_655 :
    Nat :=
  ec41470_3400_1g1_485 ec41470_3400_1g1_368

@[reducible] noncomputable def ec41470_3400_1g1_657 :
    Nat :=
  ec41470_3400_1g1_484 ec41470_3400_1g1_368

@[reducible] noncomputable def ec41470_3400_1g1_658 :
    Nat :=
  Nat.mul (nat_lit 214) ec41470_3400_1g1_642

@[reducible] noncomputable def ec41470_3400_1g1_659 :
    Nat :=
  Nat.mul (nat_lit 300) ec41470_3400_1g1_640

@[reducible] noncomputable def ec41470_3400_1g1_661 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec41470_3400_1g1_104 ec41470_3400_1g1_602

@[reducible] noncomputable def ec41470_3400_1g1_664 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17874000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) ec41470_3400_1g1_158) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17874000) ec41470_3400_1g1_158 ec41470_3400_1g1_58 ec41470_3400_1g1_549

@[reducible] noncomputable def ec41470_3400_1g1_665 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4069718705985286480145332) ec41470_3400_1g1_653

@[reducible] noncomputable def ec41470_3400_1g1_667 :
    Nat :=
  ec41470_3400_1g1_484 ec41470_3400_1g1_392

@[reducible] noncomputable def ec41470_3400_1g1_668 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 971172477846844641477622008570871290291200) ec41470_3400_1g1_652

@[reducible] noncomputable def ec41470_3400_1g1_669 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_490 (ec41470_3400_1g1_397 p)

@[reducible] noncomputable def ec41470_3400_1g1_671 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1942344955693695750710223629815464132684800) ec41470_3400_1g1_651

@[reducible] noncomputable def ec41470_3400_1g1_672 :
    Nat :=
  ec41470_3400_1g1_462 ec41470_3400_1g1_421

@[reducible] noncomputable def ec41470_3400_1g1_673 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8403704860411175970884532) ec41470_3400_1g1_650

@[reducible] noncomputable def ec41470_3400_1g1_674 :
    Nat :=
  ec41470_3400_1g1_485 ec41470_3400_1g1_392

@[reducible] noncomputable def ec41470_3400_1g1_676 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → OAI.NumberTheory.ABC.Effective.Fold.Plan p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1942344955693695750710223629815464132684800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1942344955693695750710223629815464132684800) ec41470_3400_1g1_164) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1942344955693695750710223629815464132684800) ec41470_3400_1g1_164 ec41470_3400_1g1_56 (ec41470_3400_1g1_565 p r)

@[reducible] noncomputable def ec41470_3400_1g1_677 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → OAI.NumberTheory.ABC.Effective.Fold.Plan p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 971172477846844641477622008570871290291200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 971172477846844641477622008570871290291200) ec41470_3400_1g1_163) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 971172477846844641477622008570871290291200) ec41470_3400_1g1_163 ec41470_3400_1g1_56 (ec41470_3400_1g1_567 p r)

@[reducible] noncomputable def ec41470_3400_1g1_679 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4069718705985286480145332) ec41470_3400_1g1_665

@[reducible] noncomputable def ec41470_3400_1g1_680 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8403704860411175970884532) ec41470_3400_1g1_673

@[reducible] noncomputable def ec41470_3400_1g1_681 :
    Nat :=
  ec41470_3400_1g1_485 ec41470_3400_1g1_416

@[reducible] noncomputable def ec41470_3400_1g1_682 :
    Nat :=
  ec41470_3400_1g1_484 ec41470_3400_1g1_416

@[reducible] noncomputable def ec41470_3400_1g1_683 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 971172477846844641477622008570871290291200) ec41470_3400_1g1_668

@[reducible] noncomputable def ec41470_3400_1g1_684 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1g1_669 p)

@[reducible] noncomputable def ec41470_3400_1g1_686 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1942344955693695750710223629815464132684800) ec41470_3400_1g1_671

@[reducible] noncomputable def ec41470_3400_1g1_687 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_490 (ec41470_3400_1g1_430 p)

@[reducible] noncomputable def ec41470_3400_1g1_688 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) ec41470_3400_1g1_97) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) ec41470_3400_1g1_97 ec41470_3400_1g1_420 ec41470_3400_1g1_407

@[reducible] noncomputable def ec41470_3400_1g1_689 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) ec41470_3400_1g1_87) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) ec41470_3400_1g1_87 ec41470_3400_1g1_420 ec41470_3400_1g1_408

@[reducible] noncomputable def ec41470_3400_1g1_690 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36) ec41470_3400_1g1_11) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 36) ec41470_3400_1g1_11 (ec41470_3400_1g1_557 p) (ec41470_3400_1g1_282 p)

@[reducible] noncomputable def ec41470_3400_1g1_691 :
    Nat :=
  ec41470_3400_1g1_485 ec41470_3400_1g1_438

@[reducible] noncomputable def ec41470_3400_1g1_692 :
    Nat :=
  ec41470_3400_1g1_484 ec41470_3400_1g1_438

@[reducible] noncomputable def ec41470_3400_1g1_693 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4069718705985286480145332) ec41470_3400_1g1_679

@[reducible] noncomputable def ec41470_3400_1g1_696 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1942344955693695750710223629815464132684800) ec41470_3400_1g1_686

@[reducible] noncomputable def ec41470_3400_1g1_697 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8403704860411175970884532) ec41470_3400_1g1_680

@[reducible] noncomputable def ec41470_3400_1g1_699 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 971172477846844641477622008570871290291200) ec41470_3400_1g1_683

@[reducible] noncomputable def ec41470_3400_1g1_700 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1g1_687 p)

@[reducible] noncomputable def ec41470_3400_1g1_701 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_153 (ec41470_3400_1g1_612 p) ec41470_3400_1g1_124

@[reducible] noncomputable def ec41470_3400_1g1_702 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 971172477846844641477622008570871290291200) ec41470_3400_1g1_699

@[reducible] noncomputable def ec41470_3400_1g1_703 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 90874012) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 90874012) ec41470_3400_1g1_102) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 90874012) ec41470_3400_1g1_102 (ec41470_3400_1g1_464 p) ec41470_3400_1g1_410

@[reducible] noncomputable def ec41470_3400_1g1_704 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 90886812) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 90886812) ec41470_3400_1g1_94) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 90886812) ec41470_3400_1g1_94 (ec41470_3400_1g1_464 p) ec41470_3400_1g1_414

@[reducible] noncomputable def ec41470_3400_1g1_705 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4069718705985286480145332) ec41470_3400_1g1_693

@[reducible] noncomputable def ec41470_3400_1g1_706 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4069718705985286480145332) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4069718705985286480145332) ec41470_3400_1g1_70) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4069718705985286480145332) ec41470_3400_1g1_70 (ec41470_3400_1g1_466 p) ec41470_3400_1g1_415

@[reducible] noncomputable def ec41470_3400_1g1_708 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1942344955693695750710223629815464132684800) ec41470_3400_1g1_696

@[reducible] noncomputable def ec41470_3400_1g1_709 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8403704860411175970884532) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8403704860411175970884532) ec41470_3400_1g1_98) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8403704860411175970884532) ec41470_3400_1g1_98 (ec41470_3400_1g1_466 p) ec41470_3400_1g1_413

@[reducible] noncomputable def ec41470_3400_1g1_710 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8403704860411175970884532) ec41470_3400_1g1_697

@[reducible] noncomputable def ec41470_3400_1g1_712 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) ec41470_3400_1g1_0) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) ec41470_3400_1g1_0 ec41470_3400_1g1_594 ec41470_3400_1g1_279

@[reducible] noncomputable def ec41470_3400_1g1_713 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_3400_1g1_463 p) (ec41470_3400_1g1_504 p)

@[reducible] noncomputable def ec41470_3400_1g1_714 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4069718705985286480145332) ec41470_3400_1g1_705

@[reducible] noncomputable def ec41470_3400_1g1_715 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 971172477846844641477622008570871290291200) ec41470_3400_1g1_702

@[reducible] noncomputable def ec41470_3400_1g1_716 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8403704860411175970884532) ec41470_3400_1g1_710

@[reducible] noncomputable def ec41470_3400_1g1_717 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1942344955693695750710223629815464132684800) ec41470_3400_1g1_708

@[reducible] noncomputable def ec41470_3400_1g1_718 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7346224) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7346224) ec41470_3400_1g1_92) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7346224) ec41470_3400_1g1_92 (ec41470_3400_1g1_149 p) (ec41470_3400_1g1_628 p)

@[reducible] noncomputable def ec41470_3400_1g1_719 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) ec41470_3400_1g1_9) :=
  ec41470_3400_1g1_75 ec41470_3400_1g1_611 ec41470_3400_1g1_278

@[reducible] noncomputable def ec41470_3400_1g1_723 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_530 p (ec41470_3400_1g1_475 p)

@[reducible] noncomputable def ec41470_3400_1g1_725 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8403704860411175970884532) ec41470_3400_1g1_716

@[reducible] noncomputable def ec41470_3400_1g1_726 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_3400_1g1_428 p) (ec41470_3400_1g1_576 p)

@[reducible] noncomputable def ec41470_3400_1g1_727 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 36) ec41470_3400_1g1_78 (ec41470_3400_1g1_690 p)

@[reducible] noncomputable def ec41470_3400_1g1_728 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17874000) ec41470_3400_1g1_232 ec41470_3400_1g1_664

@[reducible] noncomputable def ec41470_3400_1g1_731 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 971172477846844641477622008570871290291200) ec41470_3400_1g1_715

@[reducible] noncomputable def ec41470_3400_1g1_732 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1942344955693695750710223629815464132684800) ec41470_3400_1g1_717

@[reducible] noncomputable def ec41470_3400_1g1_736 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4069718705985286480145332) ec41470_3400_1g1_714

@[reducible] noncomputable def ec41470_3400_1g1_737 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17763960) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17763960) ec41470_3400_1g1_72) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17763960) ec41470_3400_1g1_72 ec41470_3400_1g1_194 (ec41470_3400_1g1_629 p)

@[reducible] noncomputable def ec41470_3400_1g1_742 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_153 (ec41470_3400_1g1_381 p) (ec41470_3400_1g1_539 p)

@[reducible] noncomputable def ec41470_3400_1g1_743 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1g1_723 p)

@[reducible] noncomputable def ec41470_3400_1g1_750 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 971172477846844641477622008570871290291200) ec41470_3400_1g1_731

@[reducible] noncomputable def ec41470_3400_1g1_751 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 503944) ec41470_3400_1g1_169 ec41470_3400_1g1_689

@[reducible] noncomputable def ec41470_3400_1g1_753 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8403704860411175970884532) ec41470_3400_1g1_725

@[reducible] noncomputable def ec41470_3400_1g1_754 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1942344955693695750710223629815464132684800) ec41470_3400_1g1_732

@[reducible] noncomputable def ec41470_3400_1g1_760 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1076) ec41470_3400_1g1_154 ec41470_3400_1g1_688

@[reducible] noncomputable def ec41470_3400_1g1_762 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4069718705985286480145332) ec41470_3400_1g1_736

@[reducible] noncomputable def ec41470_3400_1g1_764 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1g1_742 p)

@[reducible] noncomputable def ec41470_3400_1g1_769 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 971172477846844641477622008570871290291200) ec41470_3400_1g1_750

@[reducible] noncomputable def ec41470_3400_1g1_771 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4069718705985286480145332) ec41470_3400_1g1_762

@[reducible] noncomputable def ec41470_3400_1g1_772 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8403704860411175970884532) ec41470_3400_1g1_753

@[reducible] noncomputable def ec41470_3400_1g1_774 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1942344955693695750710223629815464132684800) ec41470_3400_1g1_754

@[reducible] noncomputable def ec41470_3400_1g1_776 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec41470_3400_1g1_100 ec41470_3400_1g1_712

@[reducible] noncomputable def ec41470_3400_1g1_778 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1942344955693695750710223629815464132684800) ec41470_3400_1g1_774

@[reducible] noncomputable def ec41470_3400_1g1_779 :
    Nat :=
  Nat.add ec41470_3400_1g1_571 ec41470_3400_1g1_502

@[reducible] noncomputable def ec41470_3400_1g1_780 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4069718705985286480145332) ec41470_3400_1g1_771

@[reducible] noncomputable def ec41470_3400_1g1_781 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 971172477846844641477622008570871290291200) ec41470_3400_1g1_769

@[reducible] noncomputable def ec41470_3400_1g1_782 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8403704860411175970884532) ec41470_3400_1g1_772

@[reducible] noncomputable def ec41470_3400_1g1_784 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 971172477846844641477622008570871290291200) ec41470_3400_1g1_781

@[reducible] noncomputable def ec41470_3400_1g1_787 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1942344955693695750710223629815464132684800) ec41470_3400_1g1_778

@[reducible] noncomputable def ec41470_3400_1g1_788 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8403704860411175970884532) ec41470_3400_1g1_782

@[reducible] noncomputable def ec41470_3400_1g1_789 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7346224) ec41470_3400_1g1_141 (ec41470_3400_1g1_718 p)

@[reducible] noncomputable def ec41470_3400_1g1_791 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4069718705985286480145332) ec41470_3400_1g1_780

@[reducible] noncomputable def ec41470_3400_1g1_792 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 90874012) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 90874012) ec41470_3400_1g1_147) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 90874012) ec41470_3400_1g1_147 ec41470_3400_1g1_61 (ec41470_3400_1g1_703 p)

@[reducible] noncomputable def ec41470_3400_1g1_794 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 90886812) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 90886812) ec41470_3400_1g1_151) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 90886812) ec41470_3400_1g1_151 ec41470_3400_1g1_61 (ec41470_3400_1g1_704 p)

@[reducible] noncomputable def ec41470_3400_1g1_795 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8403704860411175970884532) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8403704860411175970884532) ec41470_3400_1g1_148) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8403704860411175970884532) ec41470_3400_1g1_148 ec41470_3400_1g1_57 (ec41470_3400_1g1_709 p)

@[reducible] noncomputable def ec41470_3400_1g1_798 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4069718705985286480145332) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4069718705985286480145332) ec41470_3400_1g1_168) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4069718705985286480145332) ec41470_3400_1g1_168 ec41470_3400_1g1_57 (ec41470_3400_1g1_706 p)

@[reducible] noncomputable def ec41470_3400_1g1_799 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 971172477846844641477622008570871290291200) ec41470_3400_1g1_784

@[reducible] noncomputable def ec41470_3400_1g1_800 :
    Nat :=
  Nat.add ec41470_3400_1g1_591 ec41470_3400_1g1_516

@[reducible] noncomputable def ec41470_3400_1g1_801 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) ec41470_3400_1g1_109) :=
  ec41470_3400_1g1_159 ec41470_3400_1g1_58 ec41470_3400_1g1_719

@[reducible] noncomputable def ec41470_3400_1g1_802 :
    Nat :=
  Nat.add ec41470_3400_1g1_505 ec41470_3400_1g1_609

@[reducible] noncomputable def ec41470_3400_1g1_803 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8403704860411175970884532) ec41470_3400_1g1_788

@[reducible] noncomputable def ec41470_3400_1g1_804 :
    Nat :=
  Nat.add ec41470_3400_1g1_569 ec41470_3400_1g1_543

@[reducible] noncomputable def ec41470_3400_1g1_805 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4069718705985286480145332) ec41470_3400_1g1_791

@[reducible] noncomputable def ec41470_3400_1g1_806 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1942344955693695750710223629815464132684800) ec41470_3400_1g1_787

@[reducible] noncomputable def ec41470_3400_1g1_807 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_153 (ec41470_3400_1g1_337 (ec41470_3400_1g1_433 p)) (ec41470_3400_1g1_435 p)

@[reducible] noncomputable def ec41470_3400_1g1_808 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 971172477846844641477622008570871290291200) ec41470_3400_1g1_799

@[reducible] noncomputable def ec41470_3400_1g1_809 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4069718705985286480145332) ec41470_3400_1g1_805

@[reducible] noncomputable def ec41470_3400_1g1_810 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8403704860411175970884532) ec41470_3400_1g1_803

@[reducible] noncomputable def ec41470_3400_1g1_812 :
    Nat :=
  Nat.add ec41470_3400_1g1_624 ec41470_3400_1g1_495

@[reducible] noncomputable def ec41470_3400_1g1_813 :
    Nat :=
  Nat.add ec41470_3400_1g1_590 ec41470_3400_1g1_543

@[reducible] noncomputable def ec41470_3400_1g1_814 :
    Nat :=
  Nat.add ec41470_3400_1g1_598 ec41470_3400_1g1_517

@[reducible] noncomputable def ec41470_3400_1g1_815 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1942344955693695750710223629815464132684800) ec41470_3400_1g1_806

@[reducible] noncomputable def ec41470_3400_1g1_816 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) ec41470_3400_1g1_109) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_159 ec41470_3400_1g1_611 (ec41470_3400_1g1_436 p)

@[reducible] noncomputable def ec41470_3400_1g1_817 :
    Nat :=
  ec41470_3400_1g1_15 ec41470_3400_1g1_802

@[reducible] noncomputable def ec41470_3400_1g1_818 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1g1_807 p)

@[reducible] noncomputable def ec41470_3400_1g1_819 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4069718705985286480145332) ec41470_3400_1g1_809

@[reducible] noncomputable def ec41470_3400_1g1_820 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 971172477846844641477622008570871290291200) ec41470_3400_1g1_808

@[reducible] noncomputable def ec41470_3400_1g1_821 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8403704860411175970884532) ec41470_3400_1g1_810

@[reducible] noncomputable def ec41470_3400_1g1_822 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1942344955693695750710223629815464132684800) ec41470_3400_1g1_815

@[reducible] noncomputable def ec41470_3400_1g1_824 :
    Nat :=
  ec41470_3400_1g1_21 ec41470_3400_1g1_812

@[reducible] noncomputable def ec41470_3400_1g1_825 :
    Nat :=
  ec41470_3400_1g1_50 ec41470_3400_1g1_813

@[reducible] noncomputable def ec41470_3400_1g1_826 :
    Nat :=
  ec41470_3400_1g1_21 ec41470_3400_1g1_814

@[reducible] noncomputable def ec41470_3400_1g1_827 :
    Nat :=
  Nat.add ec41470_3400_1g1_647 ec41470_3400_1g1_525

@[reducible] noncomputable def ec41470_3400_1g1_828 :
    Nat :=
  Nat.add ec41470_3400_1g1_523 ec41470_3400_1g1_639

@[reducible] noncomputable def ec41470_3400_1g1_829 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 971172477846844641477622008570871290291200) ec41470_3400_1g1_820

@[reducible] noncomputable def ec41470_3400_1g1_830 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8403704860411175970884532) ec41470_3400_1g1_821

@[reducible] noncomputable def ec41470_3400_1g1_831 :
    Nat :=
  Nat.add ec41470_3400_1g1_601 ec41470_3400_1g1_566

@[reducible] noncomputable def ec41470_3400_1g1_832 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1942344955693695750710223629815464132684800) ec41470_3400_1g1_822

@[reducible] noncomputable def ec41470_3400_1g1_833 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4069718705985286480145332) ec41470_3400_1g1_819

@[reducible] noncomputable def ec41470_3400_1g1_835 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4069718705985286480145332) ec41470_3400_1g1_833

@[reducible] noncomputable def ec41470_3400_1g1_836 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 971172477846844641477622008570871290291200) ec41470_3400_1g1_829

@[reducible] noncomputable def ec41470_3400_1g1_838 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1942344955693695750710223629815464132684800) ec41470_3400_1g1_832

@[reducible] noncomputable def ec41470_3400_1g1_841 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8403704860411175970884532) ec41470_3400_1g1_830

@[reducible] noncomputable def ec41470_3400_1g1_842 :
    Nat :=
  Nat.add ec41470_3400_1g1_615 ec41470_3400_1g1_566

@[reducible] noncomputable def ec41470_3400_1g1_845 :
    Nat :=
  ec41470_3400_1g1_30 ec41470_3400_1g1_827

@[reducible] noncomputable def ec41470_3400_1g1_847 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  ec41470_3400_1g1_199 ec41470_3400_1g1_801

@[reducible] noncomputable def ec41470_3400_1g1_849 :
    Nat :=
  ec41470_3400_1g1_15 ec41470_3400_1g1_828

@[reducible] noncomputable def ec41470_3400_1g1_850 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 971172477846844641477622008570871290291200) ec41470_3400_1g1_836

@[reducible] noncomputable def ec41470_3400_1g1_851 :
    Nat :=
  Nat.add ec41470_3400_1g1_659 ec41470_3400_1g1_544

@[reducible] noncomputable def ec41470_3400_1g1_852 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4069718705985286480145332) ec41470_3400_1g1_835

@[reducible] noncomputable def ec41470_3400_1g1_853 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1942344955693695750710223629815464132684800) ec41470_3400_1g1_838

@[reducible] noncomputable def ec41470_3400_1g1_855 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8403704860411175970884532) ec41470_3400_1g1_841

@[reducible] noncomputable def ec41470_3400_1g1_857 :
    Nat :=
  Nat.add ec41470_3400_1g1_564 ec41470_3400_1g1_641

@[reducible] noncomputable def ec41470_3400_1g1_858 :
    Nat :=
  ec41470_3400_1g1_50 ec41470_3400_1g1_842

@[reducible] noncomputable def ec41470_3400_1g1_859 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_3400_1g1_818 p) (ec41470_3400_1g1_166 p)

@[reducible] noncomputable def ec41470_3400_1g1_860 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8403704860411175970884532) ec41470_3400_1g1_855

@[reducible] noncomputable def ec41470_3400_1g1_861 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4069718705985286480145332) ec41470_3400_1g1_852

@[reducible] noncomputable def ec41470_3400_1g1_864 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 971172477846844641477622008570871290291200) ec41470_3400_1g1_850

@[reducible] noncomputable def ec41470_3400_1g1_865 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_199 (ec41470_3400_1g1_816 p)

@[reducible] noncomputable def ec41470_3400_1g1_868 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1942344955693695750710223629815464132684800) ec41470_3400_1g1_853

@[reducible] noncomputable def ec41470_3400_1g1_869 :
    Nat :=
  Nat.add ec41470_3400_1g1_597 ec41470_3400_1g1_618

@[reducible] noncomputable def ec41470_3400_1g1_870 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_153 (ec41470_3400_1g1_807 p) (ec41470_3400_1g1_84 p)

@[reducible] noncomputable def ec41470_3400_1g1_871 :
    Nat :=
  ec41470_3400_1g1_30 ec41470_3400_1g1_857

@[reducible] noncomputable def ec41470_3400_1g1_872 :
    Nat :=
  ec41470_3400_1g1_30 ec41470_3400_1g1_851

@[reducible] noncomputable def ec41470_3400_1g1_875 :
    Nat :=
  Nat.add ec41470_3400_1g1_644 ec41470_3400_1g1_603

@[reducible] noncomputable def ec41470_3400_1g1_876 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 971172477846844641477622008570871290291200) ec41470_3400_1g1_864

@[reducible] noncomputable def ec41470_3400_1g1_877 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1942344955693695750710223629815464132684800) ec41470_3400_1g1_868

@[reducible] noncomputable def ec41470_3400_1g1_878 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8403704860411175970884532) ec41470_3400_1g1_860

@[reducible] noncomputable def ec41470_3400_1g1_879 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 90886812) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 90886812) ec41470_3400_1g1_218) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 90886812) ec41470_3400_1g1_218 ec41470_3400_1g1_65 (ec41470_3400_1g1_794 p)

@[reducible] noncomputable def ec41470_3400_1g1_881 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4069718705985286480145332) ec41470_3400_1g1_861

@[reducible] noncomputable def ec41470_3400_1g1_882 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_530 p (ec41470_3400_1g1_701 p)

@[reducible] noncomputable def ec41470_3400_1g1_883 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1g1_870 p)

@[reducible] noncomputable def ec41470_3400_1g1_884 :
    Nat :=
  ec41470_3400_1g1_49 ec41470_3400_1g1_869

@[reducible] noncomputable def ec41470_3400_1g1_885 :
    Nat :=
  Nat.add ec41470_3400_1g1_610 ec41470_3400_1g1_658

@[reducible] noncomputable def ec41470_3400_1g1_886 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1942344955693695750710223629815464132684800) ec41470_3400_1g1_877

@[reducible] noncomputable def ec41470_3400_1g1_887 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 971172477846844641477622008570871290291200) ec41470_3400_1g1_876

@[reducible] noncomputable def ec41470_3400_1g1_888 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8403704860411175970884532) ec41470_3400_1g1_878

@[reducible] noncomputable def ec41470_3400_1g1_889 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4069718705985286480145332) ec41470_3400_1g1_881

@[reducible] noncomputable def ec41470_3400_1g1_890 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → OAI.NumberTheory.ABC.Effective.Fold.Plan p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1942344955693695750710223629815464132684800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1942344955693695750710223629815464132684800) ec41470_3400_1g1_211) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1942344955693695750710223629815464132684800) ec41470_3400_1g1_211 (ec41470_3400_1g1_466 p) (ec41470_3400_1g1_676 p r)

@[reducible] noncomputable def ec41470_3400_1g1_891 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → OAI.NumberTheory.ABC.Effective.Fold.Plan p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 971172477846844641477622008570871290291200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 971172477846844641477622008570871290291200) ec41470_3400_1g1_228) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 971172477846844641477622008570871290291200) ec41470_3400_1g1_228 (ec41470_3400_1g1_466 p) (ec41470_3400_1g1_677 p r)

@[reducible] noncomputable def ec41470_3400_1g1_893 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8403704860411175970884532) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8403704860411175970884532) ec41470_3400_1g1_201) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8403704860411175970884532) ec41470_3400_1g1_201 (ec41470_3400_1g1_161 p) (ec41470_3400_1g1_795 p)

@[reducible] noncomputable def ec41470_3400_1g1_894 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4069718705985286480145332) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4069718705985286480145332) ec41470_3400_1g1_220) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4069718705985286480145332) ec41470_3400_1g1_220 (ec41470_3400_1g1_161 p) (ec41470_3400_1g1_798 p)

@[reducible] noncomputable def ec41470_3400_1g1_896 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 971172477846844641477622008570871290291200) ec41470_3400_1g1_887

@[reducible] noncomputable def ec41470_3400_1g1_897 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1942344955693695750710223629815464132684800) ec41470_3400_1g1_886

@[reducible] noncomputable def ec41470_3400_1g1_898 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4069718705985286480145332) ec41470_3400_1g1_889

@[reducible] noncomputable def ec41470_3400_1g1_899 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8403704860411175970884532) ec41470_3400_1g1_888

@[reducible] noncomputable def ec41470_3400_1g1_900 :
    Nat :=
  ec41470_3400_1g1_30 ec41470_3400_1g1_885

@[reducible] noncomputable def ec41470_3400_1g1_901 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17763960) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17763960) ec41470_3400_1g1_156) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17763960) ec41470_3400_1g1_156 ec41470_3400_1g1_420 (ec41470_3400_1g1_737 p)

@[reducible] noncomputable def ec41470_3400_1g1_902 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1942344955693695750710223629815464132684800) ec41470_3400_1g1_897

@[reducible] noncomputable def ec41470_3400_1g1_903 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8403704860411175970884532) ec41470_3400_1g1_899

@[reducible] noncomputable def ec41470_3400_1g1_904 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4069718705985286480145332) ec41470_3400_1g1_898

@[reducible] noncomputable def ec41470_3400_1g1_906 :
    Nat :=
  Nat.add ec41470_3400_1g1_657 ec41470_3400_1g1_643

@[reducible] noncomputable def ec41470_3400_1g1_907 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 971172477846844641477622008570871290291200) ec41470_3400_1g1_896

@[reducible] noncomputable def ec41470_3400_1g1_908 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3400_1g1_903

@[reducible] noncomputable def ec41470_3400_1g1_909 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1g1_903

@[reducible] noncomputable def ec41470_3400_1g1_910 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3400_1g1_904

@[reducible] noncomputable def ec41470_3400_1g1_911 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1g1_904

@[reducible] noncomputable def ec41470_3400_1g1_917 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1942344955693695750710223629815464132684800) ec41470_3400_1g1_902

@[reducible] noncomputable def ec41470_3400_1g1_918 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 971172477846844641477622008570871290291200) ec41470_3400_1g1_907

@[reducible] noncomputable def ec41470_3400_1g1_919 :
    Nat :=
  ec41470_3400_1g1_908 ec41470_3400_1g1_31

@[reducible] noncomputable def ec41470_3400_1g1_920 :
    Nat :=
  Nat.add ec41470_3400_1g1_681 ec41470_3400_1g1_642

@[reducible] noncomputable def ec41470_3400_1g1_921 :
    Nat :=
  ec41470_3400_1g1_910 ec41470_3400_1g1_1

@[reducible] noncomputable def ec41470_3400_1g1_922 :
    Nat :=
  ec41470_3400_1g1_911 ec41470_3400_1g1_1

@[reducible] noncomputable def ec41470_3400_1g1_924 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1942344955693695750710223629815464132684800) ec41470_3400_1g1_917

@[reducible] noncomputable def ec41470_3400_1g1_925 :
    Nat :=
  Nat.add ec41470_3400_1g1_655 ec41470_3400_1g1_667

@[reducible] noncomputable def ec41470_3400_1g1_926 :
    Nat :=
  ec41470_3400_1g1_909 ec41470_3400_1g1_31

@[reducible] noncomputable def ec41470_3400_1g1_927 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 971172477846844641477622008570871290291200) ec41470_3400_1g1_918

@[reducible] noncomputable def ec41470_3400_1g1_928 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3400_1g1_927

@[reducible] noncomputable def ec41470_3400_1g1_929 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1g1_927

@[reducible] noncomputable def ec41470_3400_1g1_932 :
    Nat :=
  ec41470_3400_1g1_911 ec41470_3400_1g1_70

@[reducible] noncomputable def ec41470_3400_1g1_933 :
    Nat :=
  ec41470_3400_1g1_928 (nat_lit 1)

@[reducible] noncomputable def ec41470_3400_1g1_934 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec41470_3400_1g1_926

@[reducible] noncomputable def ec41470_3400_1g1_935 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec41470_3400_1g1_922

@[reducible] noncomputable def ec41470_3400_1g1_937 :
    Nat :=
  ec41470_3400_1g1_909 ec41470_3400_1g1_98

@[reducible] noncomputable def ec41470_3400_1g1_938 :
    Nat :=
  ec41470_3400_1g1_929 (nat_lit 1)

@[reducible] noncomputable def ec41470_3400_1g1_940 :
    Nat :=
  Nat.mul (nat_lit 69) ec41470_3400_1g1_919

@[reducible] noncomputable def ec41470_3400_1g1_941 :
    Nat :=
  Nat.mul (nat_lit 69) ec41470_3400_1g1_921

@[reducible] noncomputable def ec41470_3400_1g1_943 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1942344955693695750710223629815464132684800) ec41470_3400_1g1_924

@[reducible] noncomputable def ec41470_3400_1g1_945 :
    Nat :=
  ec41470_3400_1g1_30 ec41470_3400_1g1_925

@[reducible] noncomputable def ec41470_3400_1g1_946 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3400_1g1_943

@[reducible] noncomputable def ec41470_3400_1g1_947 :
    Nat :=
  ec41470_3400_1g1_21 ec41470_3400_1g1_920

@[reducible] noncomputable def ec41470_3400_1g1_948 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1g1_943

@[reducible] noncomputable def ec41470_3400_1g1_950 :
    Nat :=
  ec41470_3400_1g1_910 ec41470_3400_1g1_168

@[reducible] noncomputable def ec41470_3400_1g1_952 :
    Nat :=
  ec41470_3400_1g1_928 ec41470_3400_1g1_45

@[reducible] noncomputable def ec41470_3400_1g1_953 :
    Nat :=
  ec41470_3400_1g1_908 ec41470_3400_1g1_148

@[reducible] noncomputable def ec41470_3400_1g1_954 :
    Nat :=
  ec41470_3400_1g1_948 (nat_lit 1)

@[reducible] noncomputable def ec41470_3400_1g1_955 :
    Nat :=
  ec41470_3400_1g1_909 ec41470_3400_1g1_148

@[reducible] noncomputable def ec41470_3400_1g1_956 :
    Nat :=
  ec41470_3400_1g1_946 (nat_lit 1)

@[reducible] noncomputable def ec41470_3400_1g1_957 :
    Nat :=
  ec41470_3400_1g1_911 ec41470_3400_1g1_168

@[reducible] noncomputable def ec41470_3400_1g1_959 :
    Nat :=
  ec41470_3400_1g1_929 ec41470_3400_1g1_45

@[reducible] noncomputable def ec41470_3400_1g1_962 :
    Nat :=
  Nat.mul (nat_lit 70) ec41470_3400_1g1_959

@[reducible] noncomputable def ec41470_3400_1g1_963 :
    Nat :=
  ec41470_3400_1g1_948 ec41470_3400_1g1_3

@[reducible] noncomputable def ec41470_3400_1g1_964 :
    Nat :=
  ec41470_3400_1g1_909 ec41470_3400_1g1_201

@[reducible] noncomputable def ec41470_3400_1g1_965 :
    Nat :=
  ec41470_3400_1g1_946 ec41470_3400_1g1_3

@[reducible] noncomputable def ec41470_3400_1g1_967 :
    Nat :=
  ec41470_3400_1g1_908 ec41470_3400_1g1_201

@[reducible] noncomputable def ec41470_3400_1g1_968 :
    Nat :=
  Nat.mul (nat_lit 256) ec41470_3400_1g1_953

@[reducible] noncomputable def ec41470_3400_1g1_969 :
    Nat :=
  ec41470_3400_1g1_928 ec41470_3400_1g1_96

@[reducible] noncomputable def ec41470_3400_1g1_970 :
    Nat :=
  Nat.add (nat_lit 0) ec41470_3400_1g1_959

@[reducible] noncomputable def ec41470_3400_1g1_971 :
    Nat :=
  ec41470_3400_1g1_911 ec41470_3400_1g1_220

@[reducible] noncomputable def ec41470_3400_1g1_972 :
    Nat :=
  ec41470_3400_1g1_910 ec41470_3400_1g1_220

@[reducible] noncomputable def ec41470_3400_1g1_973 :
    Nat :=
  Nat.mul (nat_lit 256) ec41470_3400_1g1_950

@[reducible] noncomputable def ec41470_3400_1g1_974 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec41470_3400_1g1_959

@[reducible] noncomputable def ec41470_3400_1g1_975 :
    Nat :=
  Nat.mul (nat_lit 18446744073709551616) ec41470_3400_1g1_952

@[reducible] noncomputable def ec41470_3400_1g1_976 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17763960) ec41470_3400_1g1_208 (ec41470_3400_1g1_901 p)

@[reducible] noncomputable def ec41470_3400_1g1_977 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_3400_1g1_764 p) (ec41470_3400_1g1_607 p)

@[reducible] noncomputable def ec41470_3400_1g1_984 :
    Nat :=
  ec41470_3400_1g1_911 ec41470_3400_1g1_267

@[reducible] noncomputable def ec41470_3400_1g1_985 :
    Nat :=
  ec41470_3400_1g1_929 ec41470_3400_1g1_163

@[reducible] noncomputable def ec41470_3400_1g1_986 :
    Nat :=
  Nat.mul (nat_lit 70) ec41470_3400_1g1_963

@[reducible] noncomputable def ec41470_3400_1g1_987 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_227 (ec41470_3400_1g1_742 p) (ec41470_3400_1g1_557 p)

@[reducible] noncomputable def ec41470_3400_1g1_989 :
    Nat :=
  Nat.mul (nat_lit 10000) ec41470_3400_1g1_972

@[reducible] noncomputable def ec41470_3400_1g1_990 :
    Nat :=
  Nat.add ec41470_3400_1g1_691 ec41470_3400_1g1_682

@[reducible] noncomputable def ec41470_3400_1g1_991 :
    Nat :=
  Nat.mul (nat_lit 10000) ec41470_3400_1g1_967

@[reducible] noncomputable def ec41470_3400_1g1_993 :
    Nat :=
  ec41470_3400_1g1_946 ec41470_3400_1g1_74

@[reducible] noncomputable def ec41470_3400_1g1_994 :
    Nat :=
  Nat.mul (nat_lit 18446744073709551616) ec41470_3400_1g1_965

@[reducible] noncomputable def ec41470_3400_1g1_995 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec41470_3400_1g1_963

@[reducible] noncomputable def ec41470_3400_1g1_996 :
    Nat :=
  ec41470_3400_1g1_909 ec41470_3400_1g1_265

@[reducible] noncomputable def ec41470_3400_1g1_998 :
    Nat :=
  Nat.add (nat_lit 0) ec41470_3400_1g1_963

@[reducible] noncomputable def ec41470_3400_1g1_1000 :
    Nat :=
  ec41470_3400_1g1_910 ec41470_3400_1g1_267

@[reducible] noncomputable def ec41470_3400_1g1_1001 :
    Nat :=
  ec41470_3400_1g1_908 ec41470_3400_1g1_265

@[reducible] noncomputable def ec41470_3400_1g1_1004 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_153 (ec41470_3400_1g1_742 p) (ec41470_3400_1g1_584 p)

@[reducible] noncomputable def ec41470_3400_1g1_1005 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → OAI.NumberTheory.ABC.Effective.Fold.Plan p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 971172477846844641477622008570871290291200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 971172477846844641477622008570871290291200) ec41470_3400_1g1_249) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 971172477846844641477622008570871290291200) ec41470_3400_1g1_249 ec41470_3400_1g1_57 (ec41470_3400_1g1_891 p r)

@[reducible] noncomputable def ec41470_3400_1g1_1006 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → OAI.NumberTheory.ABC.Effective.Fold.Plan p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1942344955693695750710223629815464132684800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1942344955693695750710223629815464132684800) ec41470_3400_1g1_264) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1942344955693695750710223629815464132684800) ec41470_3400_1g1_264 ec41470_3400_1g1_57 (ec41470_3400_1g1_890 p r)

@[reducible] noncomputable def ec41470_3400_1g1_1007 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 242793119461711160329897602810984417361919)) ec41470_3400_1g1_970

@[reducible] noncomputable def ec41470_3400_1g1_1008 :
    Nat :=
  Nat.mul (nat_lit 406) ec41470_3400_1g1_984

@[reducible] noncomputable def ec41470_3400_1g1_1009 :
    Nat :=
  Nat.mul (nat_lit 594) ec41470_3400_1g1_1001

@[reducible] noncomputable def ec41470_3400_1g1_1010 :
    Nat :=
  Nat.mul (nat_lit 406) ec41470_3400_1g1_996

@[reducible] noncomputable def ec41470_3400_1g1_1011 :
    Nat :=
  ec41470_3400_1g1_948 ec41470_3400_1g1_164

@[reducible] noncomputable def ec41470_3400_1g1_1012 :
    Nat :=
  Nat.mul (nat_lit 100) ec41470_3400_1g1_996

@[reducible] noncomputable def ec41470_3400_1g1_1013 :
    Nat :=
  ec41470_3400_1g1_909 ec41470_3400_1g1_313

@[reducible] noncomputable def ec41470_3400_1g1_1014 :
    Nat :=
  Nat.add ec41470_3400_1g1_535 ec41470_3400_1g1_817

@[reducible] noncomputable def ec41470_3400_1g1_1015 :
    Nat :=
  ec41470_3400_1g1_946 ec41470_3400_1g1_164

@[reducible] noncomputable def ec41470_3400_1g1_1016 :
    Nat :=
  ec41470_3400_1g1_910 ec41470_3400_1g1_316

@[reducible] noncomputable def ec41470_3400_1g1_1017 :
    Nat :=
  Nat.mul (nat_lit 594) ec41470_3400_1g1_1000

@[reducible] noncomputable def ec41470_3400_1g1_1018 :
    Nat :=
  ec41470_3400_1g1_911 ec41470_3400_1g1_316

@[reducible] noncomputable def ec41470_3400_1g1_1019 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 90874012) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 90874012) ec41470_3400_1g1_207) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 90874012) ec41470_3400_1g1_207 (ec41470_3400_1g1_460 p) (ec41470_3400_1g1_792 p)

@[reducible] noncomputable def ec41470_3400_1g1_1020 :
    Nat :=
  ec41470_3400_1g1_908 ec41470_3400_1g1_313

@[reducible] noncomputable def ec41470_3400_1g1_1021 :
    Nat :=
  Nat.mul (nat_lit 100) ec41470_3400_1g1_984

@[reducible] noncomputable def ec41470_3400_1g1_1022 :
    Nat :=
  ec41470_3400_1g1_929 ec41470_3400_1g1_228

@[reducible] noncomputable def ec41470_3400_1g1_1023 :
    Nat :=
  ec41470_3400_1g1_928 ec41470_3400_1g1_228

@[reducible] noncomputable def ec41470_3400_1g1_1024 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 485586238923423937598540108790332743024639)) ec41470_3400_1g1_998

@[reducible] noncomputable def ec41470_3400_1g1_1025 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1g1_1004 p)

@[reducible] noncomputable def ec41470_3400_1g1_1026 :
    Nat :=
  ec41470_3400_1g1_21 ec41470_3400_1g1_990

@[reducible] noncomputable def ec41470_3400_1g1_1027 :
    Nat :=
  ec41470_3400_1g1_948 ec41470_3400_1g1_211

@[reducible] noncomputable def ec41470_3400_1g1_1028 :
    Nat :=
  ec41470_3400_1g1_911 ec41470_3400_1g1_336

@[reducible] noncomputable def ec41470_3400_1g1_1029 :
    Nat :=
  ec41470_3400_1g1_908 ec41470_3400_1g1_355

@[reducible] noncomputable def ec41470_3400_1g1_1030 :
    Nat :=
  ec41470_3400_1g1_929 ec41470_3400_1g1_249

@[reducible] noncomputable def ec41470_3400_1g1_1031 :
    Nat :=
  ec41470_3400_1g1_946 ec41470_3400_1g1_211

@[reducible] noncomputable def ec41470_3400_1g1_1032 :
    Nat :=
  ec41470_3400_1g1_910 ec41470_3400_1g1_336

@[reducible] noncomputable def ec41470_3400_1g1_1033 :
    Nat :=
  ec41470_3400_1g1_928 ec41470_3400_1g1_249

@[reducible] noncomputable def ec41470_3400_1g1_1034 :
    Nat :=
  Nat.mul (nat_lit 65536) ec41470_3400_1g1_1023

@[reducible] noncomputable def ec41470_3400_1g1_1035 :
    Nat :=
  ec41470_3400_1g1_909 ec41470_3400_1g1_355

@[reducible] noncomputable def ec41470_3400_1g1_1036 :
    Nat :=
  ec41470_3400_1g1_946 ec41470_3400_1g1_264

@[reducible] noncomputable def ec41470_3400_1g1_1037 :
    Nat :=
  ec41470_3400_1g1_928 ec41470_3400_1g1_323

@[reducible] noncomputable def ec41470_3400_1g1_1038 :
    Nat :=
  ec41470_3400_1g1_910 ec41470_3400_1g1_372

@[reducible] noncomputable def ec41470_3400_1g1_1039 :
    Nat :=
  Nat.mul (nat_lit 65536) ec41470_3400_1g1_1031

@[reducible] noncomputable def ec41470_3400_1g1_1040 :
    Nat :=
  ec41470_3400_1g1_948 ec41470_3400_1g1_264

@[reducible] noncomputable def ec41470_3400_1g1_1041 :
    Nat :=
  ec41470_3400_1g1_929 ec41470_3400_1g1_323

@[reducible] noncomputable def ec41470_3400_1g1_1042 :
    Nat :=
  ec41470_3400_1g1_909 ec41470_3400_1g1_366

@[reducible] noncomputable def ec41470_3400_1g1_1043 :
    Nat :=
  ec41470_3400_1g1_911 ec41470_3400_1g1_372

@[reducible] noncomputable def ec41470_3400_1g1_1044 :
    Nat :=
  Nat.mul (nat_lit 256) ec41470_3400_1g1_1033

@[reducible] noncomputable def ec41470_3400_1g1_1045 :
    Nat :=
  ec41470_3400_1g1_908 ec41470_3400_1g1_366

@[reducible] noncomputable def ec41470_3400_1g1_1046 :
    Nat :=
  ec41470_3400_1g1_911 ec41470_3400_1g1_388

@[reducible] noncomputable def ec41470_3400_1g1_1047 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_3400_1g1_1025 p) ec41470_3400_1g1_60

@[reducible] noncomputable def ec41470_3400_1g1_1048 :
    Nat :=
  ec41470_3400_1g1_928 ec41470_3400_1g1_340

@[reducible] noncomputable def ec41470_3400_1g1_1049 :
    Nat :=
  ec41470_3400_1g1_948 ec41470_3400_1g1_325

@[reducible] noncomputable def ec41470_3400_1g1_1050 :
    Nat :=
  Nat.mul (nat_lit 100) ec41470_3400_1g1_1037

@[reducible] noncomputable def ec41470_3400_1g1_1051 :
    Nat :=
  Nat.mul (nat_lit 256) ec41470_3400_1g1_1036

@[reducible] noncomputable def ec41470_3400_1g1_1052 :
    Nat :=
  ec41470_3400_1g1_908 ec41470_3400_1g1_384

@[reducible] noncomputable def ec41470_3400_1g1_1053 :
    Nat :=
  ec41470_3400_1g1_929 ec41470_3400_1g1_340

@[reducible] noncomputable def ec41470_3400_1g1_1054 :
    Nat :=
  ec41470_3400_1g1_946 ec41470_3400_1g1_325

@[reducible] noncomputable def ec41470_3400_1g1_1055 :
    Nat :=
  ec41470_3400_1g1_910 ec41470_3400_1g1_388

@[reducible] noncomputable def ec41470_3400_1g1_1056 :
    Nat :=
  Nat.mul (nat_lit 406) ec41470_3400_1g1_1041

@[reducible] noncomputable def ec41470_3400_1g1_1057 :
    Nat :=
  ec41470_3400_1g1_909 ec41470_3400_1g1_384

@[reducible] noncomputable def ec41470_3400_1g1_1058 :
    Nat :=
  ec41470_3400_1g1_948 ec41470_3400_1g1_343

@[reducible] noncomputable def ec41470_3400_1g1_1059 :
    Nat :=
  ec41470_3400_1g1_928 ec41470_3400_1g1_365

@[reducible] noncomputable def ec41470_3400_1g1_1060 :
    Nat :=
  ec41470_3400_1g1_946 ec41470_3400_1g1_343

@[reducible] noncomputable def ec41470_3400_1g1_1061 :
    Nat :=
  ec41470_3400_1g1_909 ec41470_3400_1g1_426

@[reducible] noncomputable def ec41470_3400_1g1_1062 :
    Nat :=
  Nat.add ec41470_3400_1g1_779 ec41470_3400_1g1_672

@[reducible] noncomputable def ec41470_3400_1g1_1063 :
    Nat :=
  Nat.mul (nat_lit 10000) ec41470_3400_1g1_1048

@[reducible] noncomputable def ec41470_3400_1g1_1064 :
    Nat :=
  Nat.add ec41470_3400_1g1_638 ec41470_3400_1g1_804

@[reducible] noncomputable def ec41470_3400_1g1_1065 :
    Nat :=
  ec41470_3400_1g1_908 ec41470_3400_1g1_426

@[reducible] noncomputable def ec41470_3400_1g1_1066 :
    Nat :=
  Nat.mul (nat_lit 406) ec41470_3400_1g1_1049

@[reducible] noncomputable def ec41470_3400_1g1_1067 :
    Nat :=
  ec41470_3400_1g1_910 ec41470_3400_1g1_418

@[reducible] noncomputable def ec41470_3400_1g1_1068 :
    Nat :=
  Nat.mul (nat_lit 100) ec41470_3400_1g1_1054

@[reducible] noncomputable def ec41470_3400_1g1_1069 :
    Nat :=
  ec41470_3400_1g1_911 ec41470_3400_1g1_418

@[reducible] noncomputable def ec41470_3400_1g1_1070 :
    Nat :=
  Nat.add ec41470_3400_1g1_559 ec41470_3400_1g1_849

@[reducible] noncomputable def ec41470_3400_1g1_1071 :
    Nat :=
  ec41470_3400_1g1_929 ec41470_3400_1g1_365

@[reducible] noncomputable def ec41470_3400_1g1_1072 :
    Nat :=
  Nat.add ec41470_3400_1g1_522 ec41470_3400_1g1_875

@[reducible] noncomputable def ec41470_3400_1g1_1073 :
    Nat :=
  ec41470_3400_1g1_928 ec41470_3400_1g1_390

@[reducible] noncomputable def ec41470_3400_1g1_1074 :
    Nat :=
  ec41470_3400_1g1_910 ec41470_3400_1g1_445

@[reducible] noncomputable def ec41470_3400_1g1_1075 :
    Nat :=
  Nat.mul (nat_lit 10000) ec41470_3400_1g1_1060

@[reducible] noncomputable def ec41470_3400_1g1_1077 :
    Nat :=
  ec41470_3400_1g1_911 ec41470_3400_1g1_445

@[reducible] noncomputable def ec41470_3400_1g1_1078 :
    Nat :=
  ec41470_3400_1g1_946 ec41470_3400_1g1_374

@[reducible] noncomputable def ec41470_3400_1g1_1079 :
    Nat :=
  ec41470_3400_1g1_929 ec41470_3400_1g1_390

@[reducible] noncomputable def ec41470_3400_1g1_1080 :
    Nat :=
  ec41470_3400_1g1_948 ec41470_3400_1g1_374

@[reducible] noncomputable def ec41470_3400_1g1_1081 :
    Nat :=
  ec41470_3400_1g1_909 ec41470_3400_1g1_437

@[reducible] noncomputable def ec41470_3400_1g1_1082 :
    Nat :=
  ec41470_3400_1g1_908 ec41470_3400_1g1_437

@[reducible] noncomputable def ec41470_3400_1g1_1083 :
    Nat :=
  ec41470_3400_1g1_30 ec41470_3400_1g1_1064

@[reducible] noncomputable def ec41470_3400_1g1_1084 :
    Nat :=
  ec41470_3400_1g1_21 ec41470_3400_1g1_1062

@[reducible] noncomputable def ec41470_3400_1g1_1085 :
    Nat :=
  ec41470_3400_1g1_911 ec41470_3400_1g1_471

@[reducible] noncomputable def ec41470_3400_1g1_1086 :
    Nat :=
  ec41470_3400_1g1_910 ec41470_3400_1g1_471

@[reducible] noncomputable def ec41470_3400_1g1_1087 :
    Nat :=
  Nat.mul (nat_lit 1) ec41470_3400_1g1_1081

@[reducible] noncomputable def ec41470_3400_1g1_1088 :
    Nat :=
  Nat.mul (nat_lit 1) ec41470_3400_1g1_1077

@[reducible] noncomputable def ec41470_3400_1g1_1089 :
    Nat :=
  ec41470_3400_1g1_909 ec41470_3400_1g1_474

@[reducible] noncomputable def ec41470_3400_1g1_1090 :
    Nat :=
  ec41470_3400_1g1_948 ec41470_3400_1g1_386

@[reducible] noncomputable def ec41470_3400_1g1_1091 :
    Nat :=
  ec41470_3400_1g1_908 ec41470_3400_1g1_474

@[reducible] noncomputable def ec41470_3400_1g1_1092 :
    Nat :=
  ec41470_3400_1g1_928 ec41470_3400_1g1_422

@[reducible] noncomputable def ec41470_3400_1g1_1093 :
    Nat :=
  Nat.mul (nat_lit 10) ec41470_3400_1g1_1082

@[reducible] noncomputable def ec41470_3400_1g1_1094 :
    Nat :=
  ec41470_3400_1g1_929 ec41470_3400_1g1_422

@[reducible] noncomputable def ec41470_3400_1g1_1095 :
    Nat :=
  Nat.mul (nat_lit 3) ec41470_3400_1g1_1077

@[reducible] noncomputable def ec41470_3400_1g1_1096 :
    Nat :=
  Nat.mul (nat_lit 3) ec41470_3400_1g1_1081

@[reducible] noncomputable def ec41470_3400_1g1_1097 :
    Nat :=
  Nat.mul (nat_lit 10) ec41470_3400_1g1_1074

@[reducible] noncomputable def ec41470_3400_1g1_1098 :
    Nat :=
  ec41470_3400_1g1_946 ec41470_3400_1g1_386

@[reducible] noncomputable def ec41470_3400_1g1_1099 :
    Nat :=
  ec41470_3400_1g1_30 ec41470_3400_1g1_1072

@[reducible] noncomputable def ec41470_3400_1g1_1100 :
    Nat :=
  Nat.mul (nat_lit 256) ec41470_3400_1g1_1085

@[reducible] noncomputable def ec41470_3400_1g1_1101 :
    Nat :=
  ec41470_3400_1g1_909 ec41470_3400_1g1_509

@[reducible] noncomputable def ec41470_3400_1g1_1102 :
    Nat :=
  ec41470_3400_1g1_928 ec41470_3400_1g1_450

@[reducible] noncomputable def ec41470_3400_1g1_1103 :
    Nat :=
  ec41470_3400_1g1_946 ec41470_3400_1g1_419

@[reducible] noncomputable def ec41470_3400_1g1_1104 :
    Nat :=
  ec41470_3400_1g1_948 ec41470_3400_1g1_419

@[reducible] noncomputable def ec41470_3400_1g1_1105 :
    Nat :=
  ec41470_3400_1g1_908 ec41470_3400_1g1_509

@[reducible] noncomputable def ec41470_3400_1g1_1106 :
    Nat :=
  ec41470_3400_1g1_911 ec41470_3400_1g1_500

@[reducible] noncomputable def ec41470_3400_1g1_1107 :
    Nat :=
  Nat.mul (nat_lit 10) ec41470_3400_1g1_1091

@[reducible] noncomputable def ec41470_3400_1g1_1108 :
    Nat :=
  Nat.mul (nat_lit 10) ec41470_3400_1g1_1086

@[reducible] noncomputable def ec41470_3400_1g1_1109 :
    Nat :=
  ec41470_3400_1g1_929 ec41470_3400_1g1_450

@[reducible] noncomputable def ec41470_3400_1g1_1110 :
    Nat :=
  ec41470_3400_1g1_910 ec41470_3400_1g1_500

@[reducible] noncomputable def ec41470_3400_1g1_1111 :
    Nat :=
  Nat.mul (nat_lit 256) ec41470_3400_1g1_1089

@[reducible] noncomputable def ec41470_3400_1g1_1112 :
    Nat :=
  ec41470_3400_1g1_910 ec41470_3400_1g1_526

@[reducible] noncomputable def ec41470_3400_1g1_1113 :
    Nat :=
  ec41470_3400_1g1_908 ec41470_3400_1g1_531

@[reducible] noncomputable def ec41470_3400_1g1_1114 :
    Nat :=
  ec41470_3400_1g1_928 ec41470_3400_1g1_477

@[reducible] noncomputable def ec41470_3400_1g1_1115 :
    Nat :=
  ec41470_3400_1g1_948 ec41470_3400_1g1_447

@[reducible] noncomputable def ec41470_3400_1g1_1116 :
    Nat :=
  ec41470_3400_1g1_946 ec41470_3400_1g1_447

@[reducible] noncomputable def ec41470_3400_1g1_1117 :
    Nat :=
  ec41470_3400_1g1_909 ec41470_3400_1g1_531

@[reducible] noncomputable def ec41470_3400_1g1_1118 :
    Nat :=
  ec41470_3400_1g1_911 ec41470_3400_1g1_526

@[reducible] noncomputable def ec41470_3400_1g1_1119 :
    Nat :=
  ec41470_3400_1g1_929 ec41470_3400_1g1_477

@[reducible] noncomputable def ec41470_3400_1g1_1120 :
    Nat :=
  Nat.add ec41470_3400_1g1_800 ec41470_3400_1g1_692

@[reducible] noncomputable def ec41470_3400_1g1_1121 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4069718705985286480145332) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4069718705985286480145332) ec41470_3400_1g1_267) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4069718705985286480145332) ec41470_3400_1g1_267 ec41470_3400_1g1_420 (ec41470_3400_1g1_894 p)

@[reducible] noncomputable def ec41470_3400_1g1_1122 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 90886812) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 90886812) ec41470_3400_1g1_283) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 90886812) ec41470_3400_1g1_283 (ec41470_3400_1g1_460 p) (ec41470_3400_1g1_879 p)

@[reducible] noncomputable def ec41470_3400_1g1_1123 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8403704860411175970884532) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8403704860411175970884532) ec41470_3400_1g1_265) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8403704860411175970884532) ec41470_3400_1g1_265 ec41470_3400_1g1_420 (ec41470_3400_1g1_893 p)

@[reducible] noncomputable def ec41470_3400_1g1_1124 :
    Nat :=
  ec41470_3400_1g1_946 ec41470_3400_1g1_481

@[reducible] noncomputable def ec41470_3400_1g1_1125 :
    Nat :=
  ec41470_3400_1g1_911 ec41470_3400_1g1_545

@[reducible] noncomputable def ec41470_3400_1g1_1126 :
    Nat :=
  ec41470_3400_1g1_928 ec41470_3400_1g1_510

@[reducible] noncomputable def ec41470_3400_1g1_1127 :
    Nat :=
  ec41470_3400_1g1_908 ec41470_3400_1g1_553

@[reducible] noncomputable def ec41470_3400_1g1_1128 :
    Nat :=
  Nat.add ec41470_3400_1g1_674 ec41470_3400_1g1_831

@[reducible] noncomputable def ec41470_3400_1g1_1129 :
    Nat :=
  ec41470_3400_1g1_929 ec41470_3400_1g1_510

@[reducible] noncomputable def ec41470_3400_1g1_1130 :
    Nat :=
  ec41470_3400_1g1_909 ec41470_3400_1g1_553

@[reducible] noncomputable def ec41470_3400_1g1_1131 :
    Nat :=
  ec41470_3400_1g1_910 ec41470_3400_1g1_545

@[reducible] noncomputable def ec41470_3400_1g1_1132 :
    Nat :=
  ec41470_3400_1g1_948 ec41470_3400_1g1_481

@[reducible] noncomputable def ec41470_3400_1g1_1133 :
    Nat :=
  Nat.add ec41470_3400_1g1_546 ec41470_3400_1g1_906

@[reducible] noncomputable def ec41470_3400_1g1_1134 :
    Nat :=
  ec41470_3400_1g1_21 ec41470_3400_1g1_1120

@[reducible] noncomputable def ec41470_3400_1g1_1135 :
    Nat :=
  ec41470_3400_1g1_929 ec41470_3400_1g1_528

@[reducible] noncomputable def ec41470_3400_1g1_1136 :
    Nat :=
  ec41470_3400_1g1_928 ec41470_3400_1g1_528

@[reducible] noncomputable def ec41470_3400_1g1_1137 :
    Nat :=
  ec41470_3400_1g1_908 ec41470_3400_1g1_568

@[reducible] noncomputable def ec41470_3400_1g1_1138 :
    Nat :=
  ec41470_3400_1g1_910 ec41470_3400_1g1_575

@[reducible] noncomputable def ec41470_3400_1g1_1139 :
    Nat :=
  ec41470_3400_1g1_911 ec41470_3400_1g1_575

@[reducible] noncomputable def ec41470_3400_1g1_1140 :
    Nat :=
  ec41470_3400_1g1_946 ec41470_3400_1g1_499

@[reducible] noncomputable def ec41470_3400_1g1_1141 :
    Nat :=
  ec41470_3400_1g1_909 ec41470_3400_1g1_568

@[reducible] noncomputable def ec41470_3400_1g1_1142 :
    Nat :=
  ec41470_3400_1g1_948 ec41470_3400_1g1_499

@[reducible] noncomputable def ec41470_3400_1g1_1143 :
    Nat :=
  ec41470_3400_1g1_30 ec41470_3400_1g1_1128

@[reducible] noncomputable def ec41470_3400_1g1_1144 :
    Nat :=
  ec41470_3400_1g1_30 ec41470_3400_1g1_1133

@[reducible] noncomputable def ec41470_3400_1g1_1145 :
    Nat :=
  ec41470_3400_1g1_908 ec41470_3400_1g1_587

@[reducible] noncomputable def ec41470_3400_1g1_1146 :
    Nat :=
  Nat.mul (nat_lit 1) ec41470_3400_1g1_1135

@[reducible] noncomputable def ec41470_3400_1g1_1147 :
    Nat :=
  ec41470_3400_1g1_946 ec41470_3400_1g1_521

@[reducible] noncomputable def ec41470_3400_1g1_1148 :
    Nat :=
  ec41470_3400_1g1_929 ec41470_3400_1g1_554

@[reducible] noncomputable def ec41470_3400_1g1_1149 :
    Nat :=
  ec41470_3400_1g1_909 ec41470_3400_1g1_587

@[reducible] noncomputable def ec41470_3400_1g1_1150 :
    Nat :=
  ec41470_3400_1g1_948 ec41470_3400_1g1_521

@[reducible] noncomputable def ec41470_3400_1g1_1151 :
    Nat :=
  Nat.mul (nat_lit 3) ec41470_3400_1g1_1135

@[reducible] noncomputable def ec41470_3400_1g1_1152 :
    Nat :=
  ec41470_3400_1g1_928 ec41470_3400_1g1_554

@[reducible] noncomputable def ec41470_3400_1g1_1153 :
    Nat :=
  ec41470_3400_1g1_910 ec41470_3400_1g1_583

@[reducible] noncomputable def ec41470_3400_1g1_1154 :
    Nat :=
  ec41470_3400_1g1_911 ec41470_3400_1g1_583

@[reducible] noncomputable def ec41470_3400_1g1_1156 :
    Nat :=
  ec41470_3400_1g1_911 ec41470_3400_1g1_596

@[reducible] noncomputable def ec41470_3400_1g1_1157 :
    Nat :=
  ec41470_3400_1g1_948 ec41470_3400_1g1_551

@[reducible] noncomputable def ec41470_3400_1g1_1158 :
    Nat :=
  Nat.mul (nat_lit 3) ec41470_3400_1g1_1150

@[reducible] noncomputable def ec41470_3400_1g1_1159 :
    Nat :=
  ec41470_3400_1g1_929 ec41470_3400_1g1_570

@[reducible] noncomputable def ec41470_3400_1g1_1160 :
    Nat :=
  Nat.mul (nat_lit 1) ec41470_3400_1g1_1150

@[reducible] noncomputable def ec41470_3400_1g1_1161 :
    Nat :=
  ec41470_3400_1g1_909 ec41470_3400_1g1_604

@[reducible] noncomputable def ec41470_3400_1g1_1162 :
    Nat :=
  ec41470_3400_1g1_910 ec41470_3400_1g1_596

@[reducible] noncomputable def ec41470_3400_1g1_1163 :
    Nat :=
  ec41470_3400_1g1_928 ec41470_3400_1g1_570

@[reducible] noncomputable def ec41470_3400_1g1_1164 :
    Nat :=
  ec41470_3400_1g1_908 ec41470_3400_1g1_604

@[reducible] noncomputable def ec41470_3400_1g1_1165 :
    Nat :=
  ec41470_3400_1g1_946 ec41470_3400_1g1_551

@[reducible] noncomputable def ec41470_3400_1g1_1166 :
    Nat :=
  ec41470_3400_1g1_911 ec41470_3400_1g1_616

@[reducible] noncomputable def ec41470_3400_1g1_1167 :
    Nat :=
  ec41470_3400_1g1_929 ec41470_3400_1g1_582

@[reducible] noncomputable def ec41470_3400_1g1_1168 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_227 (ec41470_3400_1g1_987 p) ec41470_3400_1g1_383

@[reducible] noncomputable def ec41470_3400_1g1_1169 :
    Nat :=
  ec41470_3400_1g1_908 ec41470_3400_1g1_621

@[reducible] noncomputable def ec41470_3400_1g1_1170 :
    Nat :=
  ec41470_3400_1g1_909 ec41470_3400_1g1_621

@[reducible] noncomputable def ec41470_3400_1g1_1171 :
    Nat :=
  ec41470_3400_1g1_910 ec41470_3400_1g1_616

@[reducible] noncomputable def ec41470_3400_1g1_1172 :
    Nat :=
  ec41470_3400_1g1_928 ec41470_3400_1g1_582

@[reducible] noncomputable def ec41470_3400_1g1_1173 :
    Nat :=
  ec41470_3400_1g1_948 ec41470_3400_1g1_573

@[reducible] noncomputable def ec41470_3400_1g1_1174 :
    Nat :=
  ec41470_3400_1g1_946 ec41470_3400_1g1_573

@[reducible] noncomputable def ec41470_3400_1g1_1175 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_153 (ec41470_3400_1g1_987 p) ec41470_3400_1g1_429

@[reducible] noncomputable def ec41470_3400_1g1_1176 :
    Nat :=
  ec41470_3400_1g1_948 ec41470_3400_1g1_588

@[reducible] noncomputable def ec41470_3400_1g1_1177 :
    Nat :=
  ec41470_3400_1g1_928 ec41470_3400_1g1_599

@[reducible] noncomputable def ec41470_3400_1g1_1178 :
    Nat :=
  ec41470_3400_1g1_946 ec41470_3400_1g1_588

@[reducible] noncomputable def ec41470_3400_1g1_1179 :
    Nat :=
  ec41470_3400_1g1_929 ec41470_3400_1g1_599

@[reducible] noncomputable def ec41470_3400_1g1_1180 :
    Nat :=
  ec41470_3400_1g1_910 ec41470_3400_1g1_648

@[reducible] noncomputable def ec41470_3400_1g1_1181 :
    Nat :=
  ec41470_3400_1g1_909 ec41470_3400_1g1_637

@[reducible] noncomputable def ec41470_3400_1g1_1182 :
    Nat :=
  ec41470_3400_1g1_911 ec41470_3400_1g1_648

@[reducible] noncomputable def ec41470_3400_1g1_1183 :
    Nat :=
  ec41470_3400_1g1_908 ec41470_3400_1g1_637

@[reducible] noncomputable def ec41470_3400_1g1_1184 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1g1_1175 p)

@[reducible] noncomputable def ec41470_3400_1g1_1186 :
    Nat :=
  ec41470_3400_1g1_910 ec41470_3400_1g1_653

@[reducible] noncomputable def ec41470_3400_1g1_1187 :
    Nat :=
  ec41470_3400_1g1_946 ec41470_3400_1g1_608

@[reducible] noncomputable def ec41470_3400_1g1_1188 :
    Nat :=
  ec41470_3400_1g1_911 ec41470_3400_1g1_653

@[reducible] noncomputable def ec41470_3400_1g1_1189 :
    Nat :=
  ec41470_3400_1g1_909 ec41470_3400_1g1_650

@[reducible] noncomputable def ec41470_3400_1g1_1190 :
    Nat :=
  ec41470_3400_1g1_948 ec41470_3400_1g1_608

@[reducible] noncomputable def ec41470_3400_1g1_1191 :
    Nat :=
  Nat.mul (nat_lit 2) ec41470_3400_1g1_1178

@[reducible] noncomputable def ec41470_3400_1g1_1192 :
    Nat :=
  ec41470_3400_1g1_928 ec41470_3400_1g1_622

@[reducible] noncomputable def ec41470_3400_1g1_1193 :
    Nat :=
  ec41470_3400_1g1_929 ec41470_3400_1g1_622

@[reducible] noncomputable def ec41470_3400_1g1_1194 :
    Nat :=
  ec41470_3400_1g1_908 ec41470_3400_1g1_650

@[reducible] noncomputable def ec41470_3400_1g1_1195 :
    Nat :=
  ec41470_3400_1g1_910 ec41470_3400_1g1_665

@[reducible] noncomputable def ec41470_3400_1g1_1196 :
    Nat :=
  ec41470_3400_1g1_948 ec41470_3400_1g1_623

@[reducible] noncomputable def ec41470_3400_1g1_1197 :
    Nat :=
  ec41470_3400_1g1_946 ec41470_3400_1g1_623

@[reducible] noncomputable def ec41470_3400_1g1_1198 :
    Nat :=
  ec41470_3400_1g1_928 ec41470_3400_1g1_636

@[reducible] noncomputable def ec41470_3400_1g1_1199 :
    Nat :=
  ec41470_3400_1g1_909 ec41470_3400_1g1_673

@[reducible] noncomputable def ec41470_3400_1g1_1200 :
    Nat :=
  ec41470_3400_1g1_908 ec41470_3400_1g1_673

@[reducible] noncomputable def ec41470_3400_1g1_1201 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 28) (nat_lit 1) (ec41470_3400_1g1_1175 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 28))

@[reducible] noncomputable def ec41470_3400_1g1_1202 :
    Nat :=
  ec41470_3400_1g1_929 ec41470_3400_1g1_636

@[reducible] noncomputable def ec41470_3400_1g1_1203 :
    Nat :=
  ec41470_3400_1g1_911 ec41470_3400_1g1_665

@[reducible] noncomputable def ec41470_3400_1g1_1204 :
    Nat :=
  ec41470_3400_1g1_929 ec41470_3400_1g1_652

@[reducible] noncomputable def ec41470_3400_1g1_1205 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 90874012) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 90874012) ec41470_3400_1g1_263) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 90874012) ec41470_3400_1g1_263 ec41470_3400_1g1_420 (ec41470_3400_1g1_1019 p)

@[reducible] noncomputable def ec41470_3400_1g1_1206 :
    Nat :=
  ec41470_3400_1g1_908 ec41470_3400_1g1_680

@[reducible] noncomputable def ec41470_3400_1g1_1207 :
    Nat :=
  ec41470_3400_1g1_909 ec41470_3400_1g1_680

@[reducible] noncomputable def ec41470_3400_1g1_1208 :
    Nat :=
  ec41470_3400_1g1_946 ec41470_3400_1g1_646

@[reducible] noncomputable def ec41470_3400_1g1_1209 :
    Nat :=
  ec41470_3400_1g1_910 ec41470_3400_1g1_679

@[reducible] noncomputable def ec41470_3400_1g1_1210 :
    Nat :=
  ec41470_3400_1g1_911 ec41470_3400_1g1_679

@[reducible] noncomputable def ec41470_3400_1g1_1211 :
    Nat :=
  ec41470_3400_1g1_928 ec41470_3400_1g1_652

@[reducible] noncomputable def ec41470_3400_1g1_1212 :
    Nat :=
  ec41470_3400_1g1_948 ec41470_3400_1g1_646

@[reducible] noncomputable def ec41470_3400_1g1_1213 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → OAI.NumberTheory.ABC.Effective.Fold.Plan p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1942344955693695750710223629815464132684800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1942344955693695750710223629815464132684800) ec41470_3400_1g1_325) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1942344955693695750710223629815464132684800) ec41470_3400_1g1_325 ec41470_3400_1g1_420 (ec41470_3400_1g1_1006 p r)

@[reducible] noncomputable def ec41470_3400_1g1_1214 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → OAI.NumberTheory.ABC.Effective.Fold.Plan p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 971172477846844641477622008570871290291200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 971172477846844641477622008570871290291200) ec41470_3400_1g1_323) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 971172477846844641477622008570871290291200) ec41470_3400_1g1_323 ec41470_3400_1g1_420 (ec41470_3400_1g1_1005 p r)

@[reducible] noncomputable def ec41470_3400_1g1_1215 :
    Nat :=
  ec41470_3400_1g1_946 ec41470_3400_1g1_651

@[reducible] noncomputable def ec41470_3400_1g1_1216 :
    Nat :=
  ec41470_3400_1g1_908 ec41470_3400_1g1_697

@[reducible] noncomputable def ec41470_3400_1g1_1217 :
    Nat :=
  ec41470_3400_1g1_911 ec41470_3400_1g1_693

@[reducible] noncomputable def ec41470_3400_1g1_1218 :
    Nat :=
  ec41470_3400_1g1_948 ec41470_3400_1g1_651

@[reducible] noncomputable def ec41470_3400_1g1_1219 :
    Nat :=
  ec41470_3400_1g1_928 ec41470_3400_1g1_668

@[reducible] noncomputable def ec41470_3400_1g1_1220 :
    Nat :=
  ec41470_3400_1g1_910 ec41470_3400_1g1_693

@[reducible] noncomputable def ec41470_3400_1g1_1221 :
    Nat :=
  ec41470_3400_1g1_909 ec41470_3400_1g1_697

@[reducible] noncomputable def ec41470_3400_1g1_1222 :
    Nat :=
  ec41470_3400_1g1_929 ec41470_3400_1g1_668

@[reducible] noncomputable def ec41470_3400_1g1_1223 :
    Nat :=
  ec41470_3400_1g1_911 ec41470_3400_1g1_705

@[reducible] noncomputable def ec41470_3400_1g1_1224 :
    Nat :=
  ec41470_3400_1g1_928 ec41470_3400_1g1_683

@[reducible] noncomputable def ec41470_3400_1g1_1225 :
    Nat :=
  ec41470_3400_1g1_946 ec41470_3400_1g1_671

@[reducible] noncomputable def ec41470_3400_1g1_1226 :
    Nat :=
  ec41470_3400_1g1_929 ec41470_3400_1g1_683

@[reducible] noncomputable def ec41470_3400_1g1_1227 :
    Nat :=
  ec41470_3400_1g1_910 ec41470_3400_1g1_705

@[reducible] noncomputable def ec41470_3400_1g1_1228 :
    Nat :=
  ec41470_3400_1g1_908 ec41470_3400_1g1_710

@[reducible] noncomputable def ec41470_3400_1g1_1229 :
    Nat :=
  ec41470_3400_1g1_948 ec41470_3400_1g1_671

@[reducible] noncomputable def ec41470_3400_1g1_1230 :
    Nat :=
  ec41470_3400_1g1_909 ec41470_3400_1g1_710

@[reducible] noncomputable def ec41470_3400_1g1_1231 :
    Nat :=
  ec41470_3400_1g1_910 ec41470_3400_1g1_714

@[reducible] noncomputable def ec41470_3400_1g1_1232 :
    Nat :=
  ec41470_3400_1g1_929 ec41470_3400_1g1_699

@[reducible] noncomputable def ec41470_3400_1g1_1233 :
    Nat :=
  ec41470_3400_1g1_928 ec41470_3400_1g1_699

@[reducible] noncomputable def ec41470_3400_1g1_1234 :
    Nat :=
  ec41470_3400_1g1_948 ec41470_3400_1g1_686

@[reducible] noncomputable def ec41470_3400_1g1_1235 :
    Nat :=
  ec41470_3400_1g1_911 ec41470_3400_1g1_714

@[reducible] noncomputable def ec41470_3400_1g1_1236 :
    Nat :=
  ec41470_3400_1g1_908 ec41470_3400_1g1_716

@[reducible] noncomputable def ec41470_3400_1g1_1237 :
    Nat :=
  ec41470_3400_1g1_946 ec41470_3400_1g1_686

@[reducible] noncomputable def ec41470_3400_1g1_1238 :
    Nat :=
  ec41470_3400_1g1_909 ec41470_3400_1g1_716

@[reducible] noncomputable def ec41470_3400_1g1_1239 :
    Nat :=
  ec41470_3400_1g1_909 ec41470_3400_1g1_725

@[reducible] noncomputable def ec41470_3400_1g1_1240 :
    Nat :=
  ec41470_3400_1g1_911 ec41470_3400_1g1_736

@[reducible] noncomputable def ec41470_3400_1g1_1241 :
    Nat :=
  ec41470_3400_1g1_928 ec41470_3400_1g1_702

@[reducible] noncomputable def ec41470_3400_1g1_1242 :
    Nat :=
  ec41470_3400_1g1_929 ec41470_3400_1g1_702

@[reducible] noncomputable def ec41470_3400_1g1_1243 :
    Nat :=
  ec41470_3400_1g1_908 ec41470_3400_1g1_725

@[reducible] noncomputable def ec41470_3400_1g1_1244 :
    Nat :=
  ec41470_3400_1g1_910 ec41470_3400_1g1_736

@[reducible] noncomputable def ec41470_3400_1g1_1245 :
    Nat :=
  ec41470_3400_1g1_946 ec41470_3400_1g1_696

@[reducible] noncomputable def ec41470_3400_1g1_1246 :
    Nat :=
  ec41470_3400_1g1_948 ec41470_3400_1g1_696

@[reducible] noncomputable def ec41470_3400_1g1_1247 :
    Nat :=
  ec41470_3400_1g1_908 ec41470_3400_1g1_753

@[reducible] noncomputable def ec41470_3400_1g1_1248 :
    Nat :=
  ec41470_3400_1g1_910 ec41470_3400_1g1_762

@[reducible] noncomputable def ec41470_3400_1g1_1249 :
    Nat :=
  Nat.mul (nat_lit 610) ec41470_3400_1g1_1240

@[reducible] noncomputable def ec41470_3400_1g1_1250 :
    Nat :=
  ec41470_3400_1g1_946 ec41470_3400_1g1_708

@[reducible] noncomputable def ec41470_3400_1g1_1251 :
    Nat :=
  ec41470_3400_1g1_929 ec41470_3400_1g1_715

@[reducible] noncomputable def ec41470_3400_1g1_1252 :
    Nat :=
  ec41470_3400_1g1_928 ec41470_3400_1g1_715

@[reducible] noncomputable def ec41470_3400_1g1_1253 :
    Nat :=
  Nat.mul (nat_lit 995) ec41470_3400_1g1_1243

@[reducible] noncomputable def ec41470_3400_1g1_1254 :
    Nat :=
  Nat.mul (nat_lit 200) ec41470_3400_1g1_1239

@[reducible] noncomputable def ec41470_3400_1g1_1255 :
    Nat :=
  Nat.mul (nat_lit 995) ec41470_3400_1g1_1244

@[reducible] noncomputable def ec41470_3400_1g1_1256 :
    Nat :=
  ec41470_3400_1g1_911 ec41470_3400_1g1_762

@[reducible] noncomputable def ec41470_3400_1g1_1257 :
    Nat :=
  ec41470_3400_1g1_909 ec41470_3400_1g1_753

@[reducible] noncomputable def ec41470_3400_1g1_1258 :
    Nat :=
  ec41470_3400_1g1_948 ec41470_3400_1g1_708

@[reducible] noncomputable def ec41470_3400_1g1_1259 :
    Nat :=
  ec41470_3400_1g1_948 ec41470_3400_1g1_717

@[reducible] noncomputable def ec41470_3400_1g1_1260 :
    Nat :=
  ec41470_3400_1g1_929 ec41470_3400_1g1_731

@[reducible] noncomputable def ec41470_3400_1g1_1261 :
    Nat :=
  ec41470_3400_1g1_909 ec41470_3400_1g1_772

@[reducible] noncomputable def ec41470_3400_1g1_1262 :
    Nat :=
  ec41470_3400_1g1_946 ec41470_3400_1g1_717

@[reducible] noncomputable def ec41470_3400_1g1_1263 :
    Nat :=
  Nat.add ec41470_3400_1g1_845 ec41470_3400_1g1_825

@[reducible] noncomputable def ec41470_3400_1g1_1264 :
    Nat :=
  ec41470_3400_1g1_911 ec41470_3400_1g1_771

@[reducible] noncomputable def ec41470_3400_1g1_1265 :
    Nat :=
  ec41470_3400_1g1_910 ec41470_3400_1g1_771

@[reducible] noncomputable def ec41470_3400_1g1_1266 :
    Nat :=
  ec41470_3400_1g1_928 ec41470_3400_1g1_731

@[reducible] noncomputable def ec41470_3400_1g1_1267 :
    Nat :=
  ec41470_3400_1g1_908 ec41470_3400_1g1_772

@[reducible] noncomputable def ec41470_3400_1g1_1268 :
    Nat :=
  ec41470_3400_1g1_908 ec41470_3400_1g1_782

@[reducible] noncomputable def ec41470_3400_1g1_1269 :
    Nat :=
  ec41470_3400_1g1_948 ec41470_3400_1g1_732

@[reducible] noncomputable def ec41470_3400_1g1_1270 :
    Nat :=
  ec41470_3400_1g1_909 ec41470_3400_1g1_782

@[reducible] noncomputable def ec41470_3400_1g1_1271 :
    Nat :=
  ec41470_3400_1g1_929 ec41470_3400_1g1_750

@[reducible] noncomputable def ec41470_3400_1g1_1272 :
    Nat :=
  ec41470_3400_1g1_910 ec41470_3400_1g1_780

@[reducible] noncomputable def ec41470_3400_1g1_1273 :
    Nat :=
  ec41470_3400_1g1_928 ec41470_3400_1g1_750

@[reducible] noncomputable def ec41470_3400_1g1_1274 :
    Nat :=
  ec41470_3400_1g1_946 ec41470_3400_1g1_732

@[reducible] noncomputable def ec41470_3400_1g1_1275 :
    Nat :=
  ec41470_3400_1g1_911 ec41470_3400_1g1_780

@[reducible] noncomputable def ec41470_3400_1g1_1277 :
    Nat :=
  ec41470_3400_1g1_946 ec41470_3400_1g1_754

@[reducible] noncomputable def ec41470_3400_1g1_1278 :
    Nat :=
  ec41470_3400_1g1_911 ec41470_3400_1g1_791

@[reducible] noncomputable def ec41470_3400_1g1_1279 :
    Nat :=
  ec41470_3400_1g1_948 ec41470_3400_1g1_754

@[reducible] noncomputable def ec41470_3400_1g1_1280 :
    Nat :=
  ec41470_3400_1g1_928 ec41470_3400_1g1_769

@[reducible] noncomputable def ec41470_3400_1g1_1281 :
    Nat :=
  ec41470_3400_1g1_909 ec41470_3400_1g1_788

@[reducible] noncomputable def ec41470_3400_1g1_1282 :
    Nat :=
  ec41470_3400_1g1_910 ec41470_3400_1g1_791

@[reducible] noncomputable def ec41470_3400_1g1_1283 :
    Nat :=
  ec41470_3400_1g1_908 ec41470_3400_1g1_788

@[reducible] noncomputable def ec41470_3400_1g1_1284 :
    Nat :=
  ec41470_3400_1g1_929 ec41470_3400_1g1_769

@[reducible] noncomputable def ec41470_3400_1g1_1285 :
    Nat :=
  ec41470_3400_1g1_946 ec41470_3400_1g1_774

@[reducible] noncomputable def ec41470_3400_1g1_1286 :
    Nat :=
  ec41470_3400_1g1_911 ec41470_3400_1g1_805

@[reducible] noncomputable def ec41470_3400_1g1_1287 :
    Nat :=
  ec41470_3400_1g1_928 ec41470_3400_1g1_781

@[reducible] noncomputable def ec41470_3400_1g1_1288 :
    Nat :=
  ec41470_3400_1g1_909 ec41470_3400_1g1_803

@[reducible] noncomputable def ec41470_3400_1g1_1289 :
    Nat :=
  ec41470_3400_1g1_908 ec41470_3400_1g1_803

@[reducible] noncomputable def ec41470_3400_1g1_1290 :
    Nat :=
  ec41470_3400_1g1_910 ec41470_3400_1g1_805

@[reducible] noncomputable def ec41470_3400_1g1_1291 :
    Nat :=
  ec41470_3400_1g1_948 ec41470_3400_1g1_774

@[reducible] noncomputable def ec41470_3400_1g1_1292 :
    Nat :=
  ec41470_3400_1g1_929 ec41470_3400_1g1_781

@[reducible] noncomputable def ec41470_3400_1g1_1293 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 90874012) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 90874012) ec41470_3400_1g1_317) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 90874012) ec41470_3400_1g1_317 ec41470_3400_1g1_65 (ec41470_3400_1g1_1205 p)

@[reducible] noncomputable def ec41470_3400_1g1_1295 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 90886812) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 90886812) ec41470_3400_1g1_329) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 90886812) ec41470_3400_1g1_329 ec41470_3400_1g1_420 (ec41470_3400_1g1_1122 p)

@[reducible] noncomputable def ec41470_3400_1g1_1296 :
    Nat :=
  ec41470_3400_1g1_911 ec41470_3400_1g1_809

@[reducible] noncomputable def ec41470_3400_1g1_1297 :
    Nat :=
  ec41470_3400_1g1_948 ec41470_3400_1g1_778

@[reducible] noncomputable def ec41470_3400_1g1_1298 :
    Nat :=
  Nat.mul (nat_lit 100) ec41470_3400_1g1_1292

@[reducible] noncomputable def ec41470_3400_1g1_1299 :
    Nat :=
  ec41470_3400_1g1_946 ec41470_3400_1g1_778

@[reducible] noncomputable def ec41470_3400_1g1_1300 :
    Nat :=
  ec41470_3400_1g1_929 ec41470_3400_1g1_784

@[reducible] noncomputable def ec41470_3400_1g1_1302 :
    Nat :=
  ec41470_3400_1g1_908 ec41470_3400_1g1_810

@[reducible] noncomputable def ec41470_3400_1g1_1303 :
    Nat :=
  ec41470_3400_1g1_910 ec41470_3400_1g1_809

@[reducible] noncomputable def ec41470_3400_1g1_1304 :
    Nat :=
  ec41470_3400_1g1_928 ec41470_3400_1g1_784

@[reducible] noncomputable def ec41470_3400_1g1_1305 :
    Nat :=
  ec41470_3400_1g1_909 ec41470_3400_1g1_810

@[reducible] noncomputable def ec41470_3400_1g1_1306 :
    Nat :=
  Nat.mul (nat_lit 995) ec41470_3400_1g1_1287

@[reducible] noncomputable def ec41470_3400_1g1_1307 :
    Nat :=
  ec41470_3400_1g1_928 ec41470_3400_1g1_799

@[reducible] noncomputable def ec41470_3400_1g1_1308 :
    Nat :=
  Nat.add ec41470_3400_1g1_872 ec41470_3400_1g1_858

@[reducible] noncomputable def ec41470_3400_1g1_1309 :
    Nat :=
  ec41470_3400_1g1_946 ec41470_3400_1g1_787

@[reducible] noncomputable def ec41470_3400_1g1_1310 :
    Nat :=
  ec41470_3400_1g1_948 ec41470_3400_1g1_787

@[reducible] noncomputable def ec41470_3400_1g1_1311 :
    Nat :=
  ec41470_3400_1g1_910 ec41470_3400_1g1_819

@[reducible] noncomputable def ec41470_3400_1g1_1312 :
    Nat :=
  ec41470_3400_1g1_908 ec41470_3400_1g1_821

@[reducible] noncomputable def ec41470_3400_1g1_1313 :
    Nat :=
  ec41470_3400_1g1_929 ec41470_3400_1g1_799

@[reducible] noncomputable def ec41470_3400_1g1_1314 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4069718705985286480145332) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4069718705985286480145332) ec41470_3400_1g1_316) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4069718705985286480145332) ec41470_3400_1g1_316 (ec41470_3400_1g1_463 p) (ec41470_3400_1g1_1121 p)

@[reducible] noncomputable def ec41470_3400_1g1_1315 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8403704860411175970884532) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8403704860411175970884532) ec41470_3400_1g1_313) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8403704860411175970884532) ec41470_3400_1g1_313 (ec41470_3400_1g1_463 p) (ec41470_3400_1g1_1123 p)

@[reducible] noncomputable def ec41470_3400_1g1_1316 :
    Nat :=
  ec41470_3400_1g1_911 ec41470_3400_1g1_819

@[reducible] noncomputable def ec41470_3400_1g1_1317 :
    Nat :=
  ec41470_3400_1g1_909 ec41470_3400_1g1_821

@[reducible] noncomputable def ec41470_3400_1g1_1319 :
    Nat :=
  ec41470_3400_1g1_928 ec41470_3400_1g1_808

@[reducible] noncomputable def ec41470_3400_1g1_1320 :
    Nat :=
  ec41470_3400_1g1_909 ec41470_3400_1g1_830

@[reducible] noncomputable def ec41470_3400_1g1_1321 :
    Nat :=
  Nat.mul (nat_lit 3) ec41470_3400_1g1_1316

@[reducible] noncomputable def ec41470_3400_1g1_1322 :
    Nat :=
  ec41470_3400_1g1_929 ec41470_3400_1g1_808

@[reducible] noncomputable def ec41470_3400_1g1_1323 :
    Nat :=
  Nat.mul (nat_lit 300) ec41470_3400_1g1_1312

@[reducible] noncomputable def ec41470_3400_1g1_1324 :
    Nat :=
  ec41470_3400_1g1_946 ec41470_3400_1g1_806

@[reducible] noncomputable def ec41470_3400_1g1_1325 :
    Nat :=
  ec41470_3400_1g1_911 ec41470_3400_1g1_833

@[reducible] noncomputable def ec41470_3400_1g1_1326 :
    Nat :=
  Nat.mul (nat_lit 300) ec41470_3400_1g1_1311

@[reducible] noncomputable def ec41470_3400_1g1_1327 :
    Nat :=
  ec41470_3400_1g1_910 ec41470_3400_1g1_833

@[reducible] noncomputable def ec41470_3400_1g1_1328 :
    Nat :=
  ec41470_3400_1g1_908 ec41470_3400_1g1_830

@[reducible] noncomputable def ec41470_3400_1g1_1329 :
    Nat :=
  Nat.mul (nat_lit 3) ec41470_3400_1g1_1317

@[reducible] noncomputable def ec41470_3400_1g1_1330 :
    Nat :=
  ec41470_3400_1g1_948 ec41470_3400_1g1_806

@[reducible] noncomputable def ec41470_3400_1g1_1331 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → OAI.NumberTheory.ABC.Effective.Fold.Plan p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1942344955693695750710223629815464132684800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1942344955693695750710223629815464132684800) ec41470_3400_1g1_343) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1942344955693695750710223629815464132684800) ec41470_3400_1g1_343 (ec41470_3400_1g1_161 p) (ec41470_3400_1g1_1213 p r)

@[reducible] noncomputable def ec41470_3400_1g1_1332 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → OAI.NumberTheory.ABC.Effective.Fold.Plan p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 971172477846844641477622008570871290291200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 971172477846844641477622008570871290291200) ec41470_3400_1g1_340) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 971172477846844641477622008570871290291200) ec41470_3400_1g1_340 (ec41470_3400_1g1_161 p) (ec41470_3400_1g1_1214 p r)

@[reducible] noncomputable def ec41470_3400_1g1_1333 :
    Nat :=
  ec41470_3400_1g1_909 ec41470_3400_1g1_841

@[reducible] noncomputable def ec41470_3400_1g1_1334 :
    Nat :=
  ec41470_3400_1g1_910 ec41470_3400_1g1_835

@[reducible] noncomputable def ec41470_3400_1g1_1335 :
    Nat :=
  ec41470_3400_1g1_929 ec41470_3400_1g1_820

@[reducible] noncomputable def ec41470_3400_1g1_1336 :
    Nat :=
  ec41470_3400_1g1_908 ec41470_3400_1g1_841

@[reducible] noncomputable def ec41470_3400_1g1_1337 :
    Nat :=
  Nat.mul (nat_lit 100) ec41470_3400_1g1_1330

@[reducible] noncomputable def ec41470_3400_1g1_1338 :
    Nat :=
  ec41470_3400_1g1_946 ec41470_3400_1g1_815

@[reducible] noncomputable def ec41470_3400_1g1_1339 :
    Nat :=
  ec41470_3400_1g1_928 ec41470_3400_1g1_820

@[reducible] noncomputable def ec41470_3400_1g1_1340 :
    Nat :=
  Nat.mul (nat_lit 995) ec41470_3400_1g1_1324

@[reducible] noncomputable def ec41470_3400_1g1_1341 :
    Nat :=
  ec41470_3400_1g1_911 ec41470_3400_1g1_835

@[reducible] noncomputable def ec41470_3400_1g1_1342 :
    Nat :=
  ec41470_3400_1g1_948 ec41470_3400_1g1_815

@[reducible] noncomputable def ec41470_3400_1g1_1346 :
    Nat :=
  ec41470_3400_1g1_928 ec41470_3400_1g1_829

@[reducible] noncomputable def ec41470_3400_1g1_1347 :
    Nat :=
  ec41470_3400_1g1_909 ec41470_3400_1g1_855

@[reducible] noncomputable def ec41470_3400_1g1_1348 :
    Nat :=
  ec41470_3400_1g1_911 ec41470_3400_1g1_852

@[reducible] noncomputable def ec41470_3400_1g1_1349 :
    Nat :=
  ec41470_3400_1g1_908 ec41470_3400_1g1_855

@[reducible] noncomputable def ec41470_3400_1g1_1350 :
    Nat :=
  ec41470_3400_1g1_929 ec41470_3400_1g1_829

@[reducible] noncomputable def ec41470_3400_1g1_1351 :
    Nat :=
  ec41470_3400_1g1_948 ec41470_3400_1g1_822

@[reducible] noncomputable def ec41470_3400_1g1_1352 :
    Nat :=
  ec41470_3400_1g1_910 ec41470_3400_1g1_852

@[reducible] noncomputable def ec41470_3400_1g1_1353 :
    Nat :=
  ec41470_3400_1g1_946 ec41470_3400_1g1_822

@[reducible] noncomputable def ec41470_3400_1g1_1354 :
    Nat :=
  ec41470_3400_1g1_948 ec41470_3400_1g1_832

@[reducible] noncomputable def ec41470_3400_1g1_1355 :
    Nat :=
  Nat.add ec41470_3400_1g1_826 ec41470_3400_1g1_947

@[reducible] noncomputable def ec41470_3400_1g1_1356 :
    Nat :=
  ec41470_3400_1g1_929 ec41470_3400_1g1_836

@[reducible] noncomputable def ec41470_3400_1g1_1357 :
    Nat :=
  ec41470_3400_1g1_910 ec41470_3400_1g1_861

@[reducible] noncomputable def ec41470_3400_1g1_1358 :
    Nat :=
  ec41470_3400_1g1_928 ec41470_3400_1g1_836

@[reducible] noncomputable def ec41470_3400_1g1_1359 :
    Nat :=
  ec41470_3400_1g1_946 ec41470_3400_1g1_832

@[reducible] noncomputable def ec41470_3400_1g1_1360 :
    Nat :=
  ec41470_3400_1g1_908 ec41470_3400_1g1_860

@[reducible] noncomputable def ec41470_3400_1g1_1361 :
    Nat :=
  ec41470_3400_1g1_909 ec41470_3400_1g1_860

@[reducible] noncomputable def ec41470_3400_1g1_1362 :
    Nat :=
  ec41470_3400_1g1_911 ec41470_3400_1g1_861

@[reducible] noncomputable def ec41470_3400_1g1_1363 :
    Nat :=
  ec41470_3400_1g1_946 ec41470_3400_1g1_838

@[reducible] noncomputable def ec41470_3400_1g1_1364 :
    Nat :=
  ec41470_3400_1g1_948 ec41470_3400_1g1_838

@[reducible] noncomputable def ec41470_3400_1g1_1365 :
    Nat :=
  ec41470_3400_1g1_911 ec41470_3400_1g1_881

@[reducible] noncomputable def ec41470_3400_1g1_1366 :
    Nat :=
  ec41470_3400_1g1_929 ec41470_3400_1g1_850

@[reducible] noncomputable def ec41470_3400_1g1_1367 :
    Nat :=
  ec41470_3400_1g1_908 ec41470_3400_1g1_878

@[reducible] noncomputable def ec41470_3400_1g1_1368 :
    Nat :=
  ec41470_3400_1g1_909 ec41470_3400_1g1_878

@[reducible] noncomputable def ec41470_3400_1g1_1369 :
    Nat :=
  ec41470_3400_1g1_928 ec41470_3400_1g1_850

@[reducible] noncomputable def ec41470_3400_1g1_1370 :
    Nat :=
  ec41470_3400_1g1_910 ec41470_3400_1g1_881

@[reducible] noncomputable def ec41470_3400_1g1_1371 :
    Nat :=
  ec41470_3400_1g1_911 ec41470_3400_1g1_889

@[reducible] noncomputable def ec41470_3400_1g1_1372 :
    Nat :=
  ec41470_3400_1g1_928 ec41470_3400_1g1_864

@[reducible] noncomputable def ec41470_3400_1g1_1373 :
    Nat :=
  ec41470_3400_1g1_929 ec41470_3400_1g1_864

@[reducible] noncomputable def ec41470_3400_1g1_1374 :
    Nat :=
  ec41470_3400_1g1_909 ec41470_3400_1g1_888

@[reducible] noncomputable def ec41470_3400_1g1_1375 :
    Nat :=
  ec41470_3400_1g1_948 ec41470_3400_1g1_853

@[reducible] noncomputable def ec41470_3400_1g1_1376 :
    Nat :=
  Nat.mul (nat_lit 65536) ec41470_3400_1g1_1369

@[reducible] noncomputable def ec41470_3400_1g1_1377 :
    Nat :=
  ec41470_3400_1g1_946 ec41470_3400_1g1_853

@[reducible] noncomputable def ec41470_3400_1g1_1378 :
    Nat :=
  ec41470_3400_1g1_908 ec41470_3400_1g1_888

@[reducible] noncomputable def ec41470_3400_1g1_1380 :
    Nat :=
  ec41470_3400_1g1_910 ec41470_3400_1g1_889

@[reducible] noncomputable def ec41470_3400_1g1_1382 :
    Nat :=
  ec41470_3400_1g1_948 ec41470_3400_1g1_868

@[reducible] noncomputable def ec41470_3400_1g1_1383 :
    Nat :=
  ec41470_3400_1g1_909 ec41470_3400_1g1_899

@[reducible] noncomputable def ec41470_3400_1g1_1384 :
    Nat :=
  ec41470_3400_1g1_928 ec41470_3400_1g1_876

@[reducible] noncomputable def ec41470_3400_1g1_1385 :
    Nat :=
  ec41470_3400_1g1_908 ec41470_3400_1g1_899

@[reducible] noncomputable def ec41470_3400_1g1_1386 :
    Nat :=
  ec41470_3400_1g1_911 ec41470_3400_1g1_898

@[reducible] noncomputable def ec41470_3400_1g1_1387 :
    Nat :=
  ec41470_3400_1g1_910 ec41470_3400_1g1_898

@[reducible] noncomputable def ec41470_3400_1g1_1388 :
    Nat :=
  Nat.mul (nat_lit 214) ec41470_3400_1g1_1372

@[reducible] noncomputable def ec41470_3400_1g1_1389 :
    Nat :=
  ec41470_3400_1g1_946 ec41470_3400_1g1_868

@[reducible] noncomputable def ec41470_3400_1g1_1390 :
    Nat :=
  ec41470_3400_1g1_929 ec41470_3400_1g1_876

@[reducible] noncomputable def ec41470_3400_1g1_1391 :
    Nat :=
  Nat.mul (nat_lit 3) ec41470_3400_1g1_1373

@[reducible] noncomputable def ec41470_3400_1g1_1392 :
    Nat :=
  ec41470_3400_1g1_928 ec41470_3400_1g1_887

@[reducible] noncomputable def ec41470_3400_1g1_1393 :
    Nat :=
  ec41470_3400_1g1_946 ec41470_3400_1g1_877

@[reducible] noncomputable def ec41470_3400_1g1_1394 :
    Nat :=
  Nat.mul (nat_lit 65536) ec41470_3400_1g1_1387

@[reducible] noncomputable def ec41470_3400_1g1_1395 :
    Nat :=
  ec41470_3400_1g1_948 ec41470_3400_1g1_877

@[reducible] noncomputable def ec41470_3400_1g1_1396 :
    Nat :=
  Nat.mul (nat_lit 65536) ec41470_3400_1g1_1389

@[reducible] noncomputable def ec41470_3400_1g1_1397 :
    Nat :=
  Nat.mul (nat_lit 65536) ec41470_3400_1g1_1385

@[reducible] noncomputable def ec41470_3400_1g1_1398 :
    Nat :=
  ec41470_3400_1g1_929 ec41470_3400_1g1_887

@[reducible] noncomputable def ec41470_3400_1g1_1399 :
    Nat :=
  Nat.mul (nat_lit 3) ec41470_3400_1g1_1395

@[reducible] noncomputable def ec41470_3400_1g1_1400 :
    Nat :=
  ec41470_3400_1g1_948 ec41470_3400_1g1_886

@[reducible] noncomputable def ec41470_3400_1g1_1401 :
    Nat :=
  ec41470_3400_1g1_928 ec41470_3400_1g1_896

@[reducible] noncomputable def ec41470_3400_1g1_1402 :
    Nat :=
  Nat.mul (nat_lit 214) ec41470_3400_1g1_1393

@[reducible] noncomputable def ec41470_3400_1g1_1403 :
    Nat :=
  ec41470_3400_1g1_929 ec41470_3400_1g1_896

@[reducible] noncomputable def ec41470_3400_1g1_1404 :
    Nat :=
  ec41470_3400_1g1_946 ec41470_3400_1g1_886

@[reducible] noncomputable def ec41470_3400_1g1_1405 :
    Nat :=
  ec41470_3400_1g1_928 ec41470_3400_1g1_907

@[reducible] noncomputable def ec41470_3400_1g1_1406 :
    Nat :=
  ec41470_3400_1g1_929 ec41470_3400_1g1_907

@[reducible] noncomputable def ec41470_3400_1g1_1407 :
    Nat :=
  ec41470_3400_1g1_946 ec41470_3400_1g1_897

@[reducible] noncomputable def ec41470_3400_1g1_1408 :
    Nat :=
  ec41470_3400_1g1_948 ec41470_3400_1g1_897

@[reducible] noncomputable def ec41470_3400_1g1_1409 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 90874012) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 90874012) ec41470_3400_1g1_347) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 90874012) ec41470_3400_1g1_347 (ec41470_3400_1g1_149 p) (ec41470_3400_1g1_1293 p)

@[reducible] noncomputable def ec41470_3400_1g1_1410 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 90886812) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 90886812) ec41470_3400_1g1_349) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 90886812) ec41470_3400_1g1_349 (ec41470_3400_1g1_149 p) (ec41470_3400_1g1_1295 p)

@[reducible] noncomputable def ec41470_3400_1g1_1411 :
    Nat :=
  ec41470_3400_1g1_928 ec41470_3400_1g1_918

@[reducible] noncomputable def ec41470_3400_1g1_1412 :
    Nat :=
  ec41470_3400_1g1_946 ec41470_3400_1g1_902

@[reducible] noncomputable def ec41470_3400_1g1_1413 :
    Nat :=
  ec41470_3400_1g1_948 ec41470_3400_1g1_902

@[reducible] noncomputable def ec41470_3400_1g1_1414 :
    Nat :=
  ec41470_3400_1g1_929 ec41470_3400_1g1_918

@[reducible] noncomputable def ec41470_3400_1g1_1416 :
    Nat :=
  ec41470_3400_1g1_946 ec41470_3400_1g1_917

@[reducible] noncomputable def ec41470_3400_1g1_1417 :
    Nat :=
  ec41470_3400_1g1_948 ec41470_3400_1g1_917

@[reducible] noncomputable def ec41470_3400_1g1_1418 :
    Nat :=
  Nat.add ec41470_3400_1g1_884 ec41470_3400_1g1_1014

@[reducible] noncomputable def ec41470_3400_1g1_1419 :
    Nat :=
  Nat.add ec41470_3400_1g1_1084 ec41470_3400_1g1_824

@[reducible] noncomputable def ec41470_3400_1g1_1420 :
    Nat :=
  ec41470_3400_1g1_946 ec41470_3400_1g1_924

@[reducible] noncomputable def ec41470_3400_1g1_1421 :
    Nat :=
  ec41470_3400_1g1_948 ec41470_3400_1g1_924

@[reducible] noncomputable def ec41470_3400_1g1_1423 :
    Nat :=
  Nat.add ec41470_3400_1g1_985 ec41470_3400_1g1_938

@[reducible] noncomputable def ec41470_3400_1g1_1424 :
    Nat :=
  Nat.add ec41470_3400_1g1_991 ec41470_3400_1g1_937

@[reducible] noncomputable def ec41470_3400_1g1_1425 :
    Nat :=
  Nat.add ec41470_3400_1g1_989 ec41470_3400_1g1_932

@[reducible] noncomputable def ec41470_3400_1g1_1426 :
    Nat :=
  Nat.add ec41470_3400_1g1_941 ec41470_3400_1g1_1021

@[reducible] noncomputable def ec41470_3400_1g1_1427 :
    Nat :=
  Nat.add ec41470_3400_1g1_940 ec41470_3400_1g1_1012

@[reducible] noncomputable def ec41470_3400_1g1_1428 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 133378867199)) ec41470_3400_1g1_1424

@[reducible] noncomputable def ec41470_3400_1g1_1429 :
    Nat :=
  ec41470_3400_1g1_5 ec41470_3400_1g1_1423

@[reducible] noncomputable def ec41470_3400_1g1_1430 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 64592281599)) ec41470_3400_1g1_1425

@[reducible] noncomputable def ec41470_3400_1g1_1431 :
    Nat :=
  Nat.add ec41470_3400_1g1_1011 ec41470_3400_1g1_954

@[reducible] noncomputable def ec41470_3400_1g1_1432 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 4216584142847999996456)) ec41470_3400_1g1_1426

@[reducible] noncomputable def ec41470_3400_1g1_1433 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 8706972450815999996456)) ec41470_3400_1g1_1427

@[reducible] noncomputable def ec41470_3400_1g1_1434 :
    Nat :=
  Nat.add ec41470_3400_1g1_968 ec41470_3400_1g1_1010

@[reducible] noncomputable def ec41470_3400_1g1_1435 :
    Nat :=
  Nat.add ec41470_3400_1g1_973 ec41470_3400_1g1_1008

@[reducible] noncomputable def ec41470_3400_1g1_1436 :
    Nat :=
  ec41470_3400_1g1_27 ec41470_3400_1g1_1431

@[reducible] noncomputable def ec41470_3400_1g1_1437 :
    Nat :=
  ec41470_3400_1g1_12 ec41470_3400_1g1_1434

@[reducible] noncomputable def ec41470_3400_1g1_1438 :
    Nat :=
  ec41470_3400_1g1_12 ec41470_3400_1g1_1435

@[reducible] noncomputable def ec41470_3400_1g1_1439 :
    Nat :=
  Nat.add ec41470_3400_1g1_945 ec41470_3400_1g1_1070

@[reducible] noncomputable def ec41470_3400_1g1_1440 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → OAI.NumberTheory.ABC.Effective.Fold.Plan p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 90886812) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 90886812) ec41470_3400_1g1_368) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 90886812) ec41470_3400_1g1_368 (ec41470_3400_1g1_71 p r) (ec41470_3400_1g1_1410 p)

@[reducible] noncomputable def ec41470_3400_1g1_1441 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → OAI.NumberTheory.ABC.Effective.Fold.Plan p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 971172477846844641477622008570871290291200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 971172477846844641477622008570871290291200) ec41470_3400_1g1_365) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 971172477846844641477622008570871290291200) ec41470_3400_1g1_365 (ec41470_3400_1g1_463 p) (ec41470_3400_1g1_1332 p r)

@[reducible] noncomputable def ec41470_3400_1g1_1442 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → OAI.NumberTheory.ABC.Effective.Fold.Plan p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1942344955693695750710223629815464132684800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1942344955693695750710223629815464132684800) ec41470_3400_1g1_374) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1942344955693695750710223629815464132684800) ec41470_3400_1g1_374 (ec41470_3400_1g1_463 p) (ec41470_3400_1g1_1331 p r)

@[reducible] noncomputable def ec41470_3400_1g1_1443 :
    Nat :=
  Nat.add ec41470_3400_1g1_1073 ec41470_3400_1g1_933

@[reducible] noncomputable def ec41470_3400_1g1_1444 :
    Nat :=
  Nat.add ec41470_3400_1g1_1050 ec41470_3400_1g1_962

@[reducible] noncomputable def ec41470_3400_1g1_1445 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 1477853183)) ec41470_3400_1g1_1444

@[reducible] noncomputable def ec41470_3400_1g1_1446 :
    Nat :=
  Nat.add ec41470_3400_1g1_1087 ec41470_3400_1g1_955

@[reducible] noncomputable def ec41470_3400_1g1_1447 :
    Nat :=
  Nat.add ec41470_3400_1g1_1068 ec41470_3400_1g1_986

@[reducible] noncomputable def ec41470_3400_1g1_1448 :
    Nat :=
  Nat.add ec41470_3400_1g1_1098 ec41470_3400_1g1_956

@[reducible] noncomputable def ec41470_3400_1g1_1449 :
    Nat :=
  Nat.add ec41470_3400_1g1_1088 ec41470_3400_1g1_957

@[reducible] noncomputable def ec41470_3400_1g1_1450 :
    Nat :=
  Nat.add ec41470_3400_1g1_1020 ec41470_3400_1g1_1065

@[reducible] noncomputable def ec41470_3400_1g1_1451 :
    Nat :=
  Nat.add ec41470_3400_1g1_1063 ec41470_3400_1g1_1022

@[reducible] noncomputable def ec41470_3400_1g1_1452 :
    Nat :=
  Nat.add ec41470_3400_1g1_1000 ec41470_3400_1g1_1077

@[reducible] noncomputable def ec41470_3400_1g1_1453 :
    Nat :=
  Nat.add ec41470_3400_1g1_1001 ec41470_3400_1g1_1081

@[reducible] noncomputable def ec41470_3400_1g1_1454 :
    Nat :=
  Nat.add ec41470_3400_1g1_1016 ec41470_3400_1g1_1067

@[reducible] noncomputable def ec41470_3400_1g1_1455 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 2955706367)) ec41470_3400_1g1_1447

@[reducible] noncomputable def ec41470_3400_1g1_1456 :
    Nat :=
  Nat.add ec41470_3400_1g1_1045 ec41470_3400_1g1_1052

@[reducible] noncomputable def ec41470_3400_1g1_1457 :
    Nat :=
  Nat.add ec41470_3400_1g1_1044 ec41470_3400_1g1_1056

@[reducible] noncomputable def ec41470_3400_1g1_1458 :
    Nat :=
  Nat.add ec41470_3400_1g1_1038 ec41470_3400_1g1_1055

@[reducible] noncomputable def ec41470_3400_1g1_1459 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 126993593008127999887359)) ec41470_3400_1g1_1452

@[reducible] noncomputable def ec41470_3400_1g1_1460 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 1316184137924607999)) ec41470_3400_1g1_1451

@[reducible] noncomputable def ec41470_3400_1g1_1461 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 262233523224575999887359)) ec41470_3400_1g1_1453

@[reducible] noncomputable def ec41470_3400_1g1_1462 :
    Nat :=
  Nat.add ec41470_3400_1g1_1075 ec41470_3400_1g1_1027

@[reducible] noncomputable def ec41470_3400_1g1_1464 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 87654399)) ec41470_3400_1g1_1457

@[reducible] noncomputable def ec41470_3400_1g1_1465 :
    Nat :=
  Nat.add ec41470_3400_1g1_1051 ec41470_3400_1g1_1066

@[reducible] noncomputable def ec41470_3400_1g1_1466 :
    Nat :=
  Nat.add ec41470_3400_1g1_1017 ec41470_3400_1g1_1100

@[reducible] noncomputable def ec41470_3400_1g1_1467 :
    Nat :=
  Nat.add ec41470_3400_1g1_1009 ec41470_3400_1g1_1111

@[reducible] noncomputable def ec41470_3400_1g1_1468 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 2632368275849215999)) ec41470_3400_1g1_1462

@[reducible] noncomputable def ec41470_3400_1g1_1469 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 1024349700095999999599)) ec41470_3400_1g1_1467

@[reducible] noncomputable def ec41470_3400_1g1_1470 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 496068722687999999599)) ec41470_3400_1g1_1466

@[reducible] noncomputable def ec41470_3400_1g1_1471 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 175308799)) ec41470_3400_1g1_1465

@[reducible] noncomputable def ec41470_3400_1g1_1472 :
    Nat :=
  Nat.add ec41470_3400_1g1_1026 ec41470_3400_1g1_1134

@[reducible] noncomputable def ec41470_3400_1g1_1474 :
    Nat :=
  Nat.add ec41470_3400_1g1_969 ec41470_3400_1g1_1167

@[reducible] noncomputable def ec41470_3400_1g1_1475 :
    Nat :=
  Nat.add ec41470_3400_1g1_1167 ec41470_3400_1g1_974

@[reducible] noncomputable def ec41470_3400_1g1_1476 :
    Nat :=
  Nat.add ec41470_3400_1g1_1146 ec41470_3400_1g1_1030

@[reducible] noncomputable def ec41470_3400_1g1_1477 :
    Nat :=
  Nat.add ec41470_3400_1g1_1136 ec41470_3400_1g1_1041

@[reducible] noncomputable def ec41470_3400_1g1_1478 :
    Nat :=
  Nat.add ec41470_3400_1g1_1083 ec41470_3400_1g1_1099

@[reducible] noncomputable def ec41470_3400_1g1_1479 :
    Nat :=
  Nat.add ec41470_3400_1g1_1125 ec41470_3400_1g1_1046

@[reducible] noncomputable def ec41470_3400_1g1_1480 :
    Nat :=
  Nat.add ec41470_3400_1g1_1130 ec41470_3400_1g1_1057

@[reducible] noncomputable def ec41470_3400_1g1_1481 :
    Nat :=
  ec41470_3400_1g1_5 ec41470_3400_1g1_1474

@[reducible] noncomputable def ec41470_3400_1g1_1482 :
    Nat :=
  Nat.add ec41470_3400_1g1_871 ec41470_3400_1g1_1263

@[reducible] noncomputable def ec41470_3400_1g1_1483 :
    Nat :=
  Nat.add ec41470_3400_1g1_1059 ec41470_3400_1g1_1126

@[reducible] noncomputable def ec41470_3400_1g1_1484 :
    Nat :=
  Nat.add ec41470_3400_1g1_1092 ec41470_3400_1g1_1102

@[reducible] noncomputable def ec41470_3400_1g1_1485 :
    Nat :=
  Nat.add ec41470_3400_1g1_1176 ec41470_3400_1g1_995

@[reducible] noncomputable def ec41470_3400_1g1_1486 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 112197631999)) ec41470_3400_1g1_1477

@[reducible] noncomputable def ec41470_3400_1g1_1487 :
    Nat :=
  ec41470_3400_1g1_32 ec41470_3400_1g1_1479

@[reducible] noncomputable def ec41470_3400_1g1_1488 :
    Nat :=
  ec41470_3400_1g1_32 ec41470_3400_1g1_1480

@[reducible] noncomputable def ec41470_3400_1g1_1489 :
    Nat :=
  Nat.add ec41470_3400_1g1_1147 ec41470_3400_1g1_1049

@[reducible] noncomputable def ec41470_3400_1g1_1490 :
    Nat :=
  Nat.add ec41470_3400_1g1_1217 ec41470_3400_1g1_935

@[reducible] noncomputable def ec41470_3400_1g1_1491 :
    Nat :=
  Nat.add ec41470_3400_1g1_1160 ec41470_3400_1g1_1040

@[reducible] noncomputable def ec41470_3400_1g1_1492 :
    Nat :=
  Nat.add ec41470_3400_1g1_1141 ec41470_3400_1g1_1061

@[reducible] noncomputable def ec41470_3400_1g1_1493 :
    Nat :=
  Nat.add ec41470_3400_1g1_1221 ec41470_3400_1g1_934

@[reducible] noncomputable def ec41470_3400_1g1_1494 :
    Nat :=
  Nat.add ec41470_3400_1g1_1139 ec41470_3400_1g1_1069

@[reducible] noncomputable def ec41470_3400_1g1_1495 :
    Nat :=
  Nat.add ec41470_3400_1g1_993 ec41470_3400_1g1_1190

@[reducible] noncomputable def ec41470_3400_1g1_1496 :
    Nat :=
  Nat.add ec41470_3400_1g1_1206 ec41470_3400_1g1_964

@[reducible] noncomputable def ec41470_3400_1g1_1497 :
    Nat :=
  Nat.add ec41470_3400_1g1_1209 ec41470_3400_1g1_971

@[reducible] noncomputable def ec41470_3400_1g1_1498 :
    Nat :=
  Nat.add ec41470_3400_1g1_1110 ec41470_3400_1g1_1112

@[reducible] noncomputable def ec41470_3400_1g1_1499 :
    Nat :=
  Nat.add ec41470_3400_1g1_1105 ec41470_3400_1g1_1113

@[reducible] noncomputable def ec41470_3400_1g1_1500 :
    Nat :=
  Nat.add ec41470_3400_1g1_1103 ec41470_3400_1g1_1116

@[reducible] noncomputable def ec41470_3400_1g1_1501 :
    Nat :=
  Nat.add ec41470_3400_1g1_1078 ec41470_3400_1g1_1140

@[reducible] noncomputable def ec41470_3400_1g1_1502 :
    Nat :=
  ec41470_3400_1g1_32 ec41470_3400_1g1_1492

@[reducible] noncomputable def ec41470_3400_1g1_1503 :
    Nat :=
  ec41470_3400_1g1_32 ec41470_3400_1g1_1494

@[reducible] noncomputable def ec41470_3400_1g1_1504 :
    Nat :=
  ec41470_3400_1g1_27 ec41470_3400_1g1_1495

@[reducible] noncomputable def ec41470_3400_1g1_1505 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 224395263999)) ec41470_3400_1g1_1489

@[reducible] noncomputable def ec41470_3400_1g1_1506 :
    Nat :=
  Nat.add ec41470_3400_1g1_1238 ec41470_3400_1g1_934

@[reducible] noncomputable def ec41470_3400_1g1_1507 :
    Nat :=
  Nat.add ec41470_3400_1g1_1235 ec41470_3400_1g1_935

@[reducible] noncomputable def ec41470_3400_1g1_1508 :
    Nat :=
  ec41470_3400_1g1_41 ec41470_3400_1g1_1497

@[reducible] noncomputable def ec41470_3400_1g1_1509 :
    Nat :=
  ec41470_3400_1g1_16 ec41470_3400_1g1_1496

@[reducible] noncomputable def ec41470_3400_1g1_1510 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) ec41470_3400_1g1_39) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 28) ec41470_3400_1g1_39 (ec41470_3400_1g1_1004 p) (ec41470_3400_1g1_1201 p)

@[reducible] noncomputable def ec41470_3400_1g1_1514 :
    Nat :=
  Nat.add ec41470_3400_1g1_1171 ec41470_3400_1g1_1106

@[reducible] noncomputable def ec41470_3400_1g1_1515 :
    Nat :=
  Nat.add ec41470_3400_1g1_1169 ec41470_3400_1g1_1101

@[reducible] noncomputable def ec41470_3400_1g1_1516 :
    Nat :=
  Nat.add ec41470_3400_1g1_900 ec41470_3400_1g1_1308

@[reducible] noncomputable def ec41470_3400_1g1_1517 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 28) ec41470_3400_1g1_85 (ec41470_3400_1g1_1510 p)

@[reducible] noncomputable def ec41470_3400_1g1_1518 :
    Nat :=
  Nat.add ec41470_3400_1g1_1186 ec41470_3400_1g1_1095

@[reducible] noncomputable def ec41470_3400_1g1_1519 :
    Nat :=
  Nat.add ec41470_3400_1g1_975 ec41470_3400_1g1_1260

@[reducible] noncomputable def ec41470_3400_1g1_1520 :
    Nat :=
  Nat.add ec41470_3400_1g1_1179 ec41470_3400_1g1_1109

@[reducible] noncomputable def ec41470_3400_1g1_1521 :
    Nat :=
  Nat.add ec41470_3400_1g1_1143 ec41470_3400_1g1_1144

@[reducible] noncomputable def ec41470_3400_1g1_1522 :
    Nat :=
  Nat.add ec41470_3400_1g1_1194 ec41470_3400_1g1_1096

@[reducible] noncomputable def ec41470_3400_1g1_1526 :
    Nat :=
  ec41470_3400_1g1_32 ec41470_3400_1g1_1515

@[reducible] noncomputable def ec41470_3400_1g1_1527 :
    Nat :=
  ec41470_3400_1g1_32 ec41470_3400_1g1_1514

@[reducible] noncomputable def ec41470_3400_1g1_1528 :
    Nat :=
  ec41470_3400_1g1_32 ec41470_3400_1g1_1518

@[reducible] noncomputable def ec41470_3400_1g1_1529 :
    Nat :=
  ec41470_3400_1g1_5 ec41470_3400_1g1_1520

@[reducible] noncomputable def ec41470_3400_1g1_1530 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 13161841379245992345574)) ec41470_3400_1g1_1519

@[reducible] noncomputable def ec41470_3400_1g1_1531 :
    Nat :=
  ec41470_3400_1g1_32 ec41470_3400_1g1_1522

@[reducible] noncomputable def ec41470_3400_1g1_1532 :
    Nat :=
  Nat.add ec41470_3400_1g1_1284 ec41470_3400_1g1_974

@[reducible] noncomputable def ec41470_3400_1g1_1533 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 90874012) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 90874012) ec41470_3400_1g1_371) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 90874012) ec41470_3400_1g1_371 (ec41470_3400_1g1_700 p) (ec41470_3400_1g1_1409 p)

@[reducible] noncomputable def ec41470_3400_1g1_1534 :
    Nat :=
  Nat.add ec41470_3400_1g1_1153 ec41470_3400_1g1_1162

@[reducible] noncomputable def ec41470_3400_1g1_1535 :
    Nat :=
  Nat.add ec41470_3400_1g1_1152 ec41470_3400_1g1_1163

@[reducible] noncomputable def ec41470_3400_1g1_1536 :
    Nat :=
  Nat.add ec41470_3400_1g1_1145 ec41470_3400_1g1_1164

@[reducible] noncomputable def ec41470_3400_1g1_1537 :
    Nat :=
  Nat.add ec41470_3400_1g1_1268 ec41470_3400_1g1_1013

@[reducible] noncomputable def ec41470_3400_1g1_1538 :
    Nat :=
  Nat.add ec41470_3400_1g1_1241 ec41470_3400_1g1_1053

@[reducible] noncomputable def ec41470_3400_1g1_1539 :
    Nat :=
  Nat.add ec41470_3400_1g1_1272 ec41470_3400_1g1_1018

@[reducible] noncomputable def ec41470_3400_1g1_1540 :
    Nat :=
  Nat.add ec41470_3400_1g1_1193 ec41470_3400_1g1_1129

@[reducible] noncomputable def ec41470_3400_1g1_1541 :
    Nat :=
  Nat.add ec41470_3400_1g1_1196 ec41470_3400_1g1_1115

@[reducible] noncomputable def ec41470_3400_1g1_1542 :
    Nat :=
  Nat.add ec41470_3400_1g1_1165 ec41470_3400_1g1_1174

end

end Plan
end OAI.NumberTheory.ABC.Effective.Fold
end


