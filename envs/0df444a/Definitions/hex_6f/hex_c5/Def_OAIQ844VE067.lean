-- Prove2me | Definitions.hex_6f.hex_c5.Def_OAIQ844VE067
-- name    : OAIQ844VE067
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T17:11:49.383336+00:00
-- url     : https://prove2.me/theorems/6fc513aa-15f6-58e8-bb70-8718262bc712
-- title:
--   Definitions bundle OAIQ844VE067 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 100 declarations of OpenAI's Lean: 51 definitions and 49 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1199`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1209`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1212`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1257`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1479`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1636`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1659`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1715`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1805`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1840`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_2184`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_2207`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_4135`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_4140`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_4143`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_4161`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_4162`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_4187`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_4191`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_4192`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_4201`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_4216`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_4219`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_4220`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_4223`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_4465`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_4493`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_4507`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_4530`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_4692`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_4858`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_4863`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_4869`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_5000`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_5067`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_5137`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_5146`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_5333`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_5344`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_5389` and 11 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Jacobian_ShortRows`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/ShortRows.lean), [`EffectiveVojta_Obstruction_TransportParameters`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/TransportParameters.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE034`, `OAIQ844VE035`, `OAIQ844VE036` and `OAIQ844VE037` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE092`, `OAIQ844VE095`, `OAIQ844VE096` and `OAIQ844VE097`.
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
import Mathlib.RingTheory.WittVector.Teichmuller
import Mathlib.RingTheory.WittVector.Truncated
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.GCongr
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_72.hex_a2.Def_OAIQ844VE034
import Definitions.hex_24.hex_21.Def_OAIQ844VE035
import Definitions.hex_3d.hex_1f.Def_OAIQ844VE036
import Definitions.hex_9a.hex_85.Def_OAIQ844VE037

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_ShortRows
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

/-! ## Monomial estimates -/

/-! ## Target -/

theorem ec27162_8072_1_940 :
    @Eq.{1} Real ec27162_8072_1_779 ec27162_8072_1_779 :=
  @rfl.{1} Real ec27162_8072_1_779

theorem ec27162_8072_1_1069 :
    @Eq.{1} (Real → Real → Real) ec27162_8072_1_837 ec27162_8072_1_837 :=
  ec27162_8072_1_129 ec27162_8072_1_837

theorem ec27162_8072_1_1094 :
    @Eq.{1} (Real → Real → Real) ec27162_8072_1_900 ec27162_8072_1_900 :=
  ec27162_8072_1_129 ec27162_8072_1_900

theorem ec27162_8072_1_1102 :
    ∀ {a b : Real} {a' b' c : Nat}, @Eq.{1} (Real → Real → Real) ec27162_8072_1_900 (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real ec27162_8072_1_8)))) → @Mathlib.Meta.NormNum.IsNat.{0} Real (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} Real (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Real (@Semiring.toNonAssocSemiring.{0} Real ec27162_8072_1_8))) a a' → @Mathlib.Meta.NormNum.IsNat.{0} Real (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} Real (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Real (@Semiring.toNonAssocSemiring.{0} Real ec27162_8072_1_8))) b b' → @Eq.{1} Nat (Nat.mul a' b') c → @Mathlib.Meta.NormNum.IsNat.{0} Real (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} Real (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Real (@Semiring.toNonAssocSemiring.{0} Real ec27162_8072_1_8))) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real ec27162_8072_1_8))) a b) c :=
  @Mathlib.Meta.NormNum.isNat_mul.{0} Real ec27162_8072_1_8 ec27162_8072_1_900

theorem ec27162_8072_1_1175 :
    ∀ {a b : Real} {a' b' c : Int}, @Eq.{1} (Real → Real → Real) ec27162_8072_1_837 (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@Ring.toSemiring.{0} Real ec27162_8072_1_248))))) → @Mathlib.Meta.NormNum.IsInt.{0} Real ec27162_8072_1_248 a a' → @Mathlib.Meta.NormNum.IsInt.{0} Real ec27162_8072_1_248 b b' → @Eq.{1} Int (Int.add a' b') c → @Mathlib.Meta.NormNum.IsInt.{0} Real ec27162_8072_1_248 (ec27162_8072_1_837 a b) c :=
  @Mathlib.Meta.NormNum.isInt_add.{0} Real ec27162_8072_1_248 ec27162_8072_1_837

@[reducible] noncomputable def ec27162_8072_1_1199 :
    Real → Real :=
  ec27162_8072_1_837 ec27162_8072_1_563

@[reducible] noncomputable def ec27162_8072_1_1209 :
    Real → Real :=
  ec27162_8072_1_837 ec27162_8072_1_595

@[reducible] noncomputable def ec27162_8072_1_1212 :
    Real → Real :=
  ec27162_8072_1_837 ec27162_8072_1_573

@[reducible] noncomputable def ec27162_8072_1_1257 :
    Real → Real :=
  ec27162_8072_1_900 ec27162_8072_1_780

theorem ec27162_8072_1_1291 :
    ∀ (f : Real → Prop), @Eq.{1} Real ec27162_8072_1_779 ec27162_8072_1_779 → @Eq.{1} Prop (f ec27162_8072_1_779) (f ec27162_8072_1_779) :=
  @ec27162_8072_1_14 ec27162_8072_1_779 ec27162_8072_1_779

theorem ec27162_8072_1_1438 :
    @Mathlib.Meta.NormNum.IsInt.{0} Real ec27162_8072_1_248 ec27162_8072_1_779 (Int.ofNat (nat_lit 1)) :=
  @ec27162_8072_1_415 ec27162_8072_1_779 (nat_lit 1) ec27162_8072_1_775

theorem ec27162_8072_1_1445 :
    ∀ (B : Real) {b : Real}, @LE.le.{0} Real (@Preorder.toLE.{0} Real (@PartialOrder.toPreorder.{0} Real Real.partialOrder)) (ec27162_8072_1_1322 B) b → @LE.le.{0} Real (@Preorder.toLE.{0} Real (@PartialOrder.toPreorder.{0} Real Real.partialOrder)) (@HSub.hSub.{0, 0, 0} Real Real Real (@instHSub.{0} Real (@SubNegMonoid.toSub.{0} Real (@AddGroup.toSubNegMonoid.{0} Real (@AddGroupWithOne.toAddGroup.{0} Real (@Ring.toAddGroupWithOne.{0} Real Real.instRing))))) (ec27162_8072_1_1322 B) b) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@Ring.toSemiring.{0} Real Real.instRing))))) :=
  fun (B : Real) ↦ @ec27162_8072_1_218 (ec27162_8072_1_1322 B)

@[reducible] noncomputable def ec27162_8072_1_1479 :
    Real :=
  ec27162_8072_1_1209 ec27162_8072_1_790

theorem ec27162_8072_1_1548 :
    @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) ec27162_8072_1_1479 (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) ec27162_8072_1_1479 :=
  ec27162_8072_1_15 ec27162_8072_1_1479

theorem ec27162_8072_1_1602 :
    @Eq.{1} Real ec27162_8072_1_779 ec27162_8072_1_779 :=
  @Eq.symm.{1} Real ec27162_8072_1_779 ec27162_8072_1_779 ec27162_8072_1_940

@[reducible] noncomputable def ec27162_8072_1_1636 :
    Real → Real → Real :=
  fun (B : Real) ↦ ec27162_8072_1_900 (ec27162_8072_1_1024 B ec27162_8072_1_784)

@[reducible] noncomputable def ec27162_8072_1_1659 :
    Real → Real → Real :=
  fun (B : Real) ↦ ec27162_8072_1_987 (ec27162_8072_1_1322 B)

@[reducible] noncomputable def ec27162_8072_1_1715 :
    Real → Real → Real :=
  fun (B : Real) ↦ ec27162_8072_1_1113 (ec27162_8072_1_1322 B)

@[reducible] noncomputable def ec27162_8072_1_1805 :
    Real → Real :=
  fun (B : Real) ↦ ec27162_8072_1_1636 B ec27162_8072_1_568

@[reducible] noncomputable def ec27162_8072_1_1840 :
    Real → Real :=
  fun (B : Real) ↦ ec27162_8072_1_1636 B ec27162_8072_1_779

theorem ec27162_8072_1_1953 :
    ∀ (B : Real) {e2 t1 t2 : Real}, @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@Ring.toSemiring.{0} Real ec27162_8072_1_158)))) ec27162_8072_1_1183 (ec27162_8072_1_1322 B)) t1 → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@Ring.toSemiring.{0} Real ec27162_8072_1_158)))) ec27162_8072_1_1183 e2) t2 → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@Ring.toSemiring.{0} Real ec27162_8072_1_158)))) ec27162_8072_1_1183 (@HSub.hSub.{0, 0, 0} Real Real Real (@instHSub.{0} Real (@SubNegMonoid.toSub.{0} Real (@AddGroup.toSubNegMonoid.{0} Real (@AddGroupWithOne.toAddGroup.{0} Real (@Ring.toAddGroupWithOne.{0} Real ec27162_8072_1_158))))) (ec27162_8072_1_1322 B) e2)) (@HSub.hSub.{0, 0, 0} Real Real Real (@instHSub.{0} Real (@SubNegMonoid.toSub.{0} Real (@AddGroup.toSubNegMonoid.{0} Real (@AddGroupWithOne.toAddGroup.{0} Real (@Ring.toAddGroupWithOne.{0} Real ec27162_8072_1_158))))) t1 t2) :=
  fun (B : Real) ↦ @Mathlib.Tactic.CancelDenoms.sub_subst.{0} Real ec27162_8072_1_158 ec27162_8072_1_1183 (ec27162_8072_1_1322 B)

theorem ec27162_8072_1_2118 :
    @Eq.{1} Real ec27162_8072_1_1183 (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@Nat.rawCast.{0} Real (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} Real (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Real (@Semiring.toNonAssocSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (nat_lit 10)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) :=
  @ec27162_8072_1_22 ec27162_8072_1_1183 (nat_lit 10) ec27162_8072_1_1700

@[reducible] noncomputable def ec27162_8072_1_2184 :
    Real → Real :=
  fun (B : Real) ↦ ec27162_8072_1_837 (ec27162_8072_1_1805 B) ec27162_8072_1_790

@[reducible] noncomputable def ec27162_8072_1_2207 :
    Real → Real :=
  fun (B : Real) ↦ ec27162_8072_1_837 (ec27162_8072_1_1840 B) ec27162_8072_1_790

theorem ec27162_8072_1_2210 :
    ∀ (B : Real), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) (ec27162_8072_1_2184 B)) (ec27162_8072_1_2184 B) :=
  fun (B : Real) ↦ ec27162_8072_1_105 (ec27162_8072_1_2184 B)

theorem ec27162_8072_1_2225 :
    ∀ (B : Real) {b c d : Real}, @Eq.{1} Real (@Neg.neg.{0} Real (@NegZeroClass.toNeg.{0} Real (@SubNegZeroMonoid.toNegZeroClass.{0} Real (@SubtractionMonoid.toSubNegZeroMonoid.{0} Real (@SubtractionCommMonoid.toSubtractionMonoid.{0} Real (@AddCommGroup.toDivisionAddCommMonoid.{0} Real (@Ring.toAddCommGroup.{0} Real (@CommRing.toRing.{0} Real Real.commRing))))))) b) c → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real (@CommRing.toCommSemiring.{0} Real Real.commRing))))) (ec27162_8072_1_2207 B) c) d → @Eq.{1} Real (@HSub.hSub.{0, 0, 0} Real Real Real (@instHSub.{0} Real (@SubNegMonoid.toSub.{0} Real (@AddGroup.toSubNegMonoid.{0} Real (@AddGroupWithOne.toAddGroup.{0} Real (@Ring.toAddGroupWithOne.{0} Real (@CommRing.toRing.{0} Real Real.commRing)))))) (ec27162_8072_1_2207 B) b) d :=
  fun (B : Real) ↦ @ec27162_8072_1_63 (ec27162_8072_1_2207 B)

theorem ec27162_8072_1_2227 :
    ∀ (B : Real), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec27162_8072_1_2207 B) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) (ec27162_8072_1_2207 B) :=
  fun (B : Real) ↦ ec27162_8072_1_15 (ec27162_8072_1_2207 B)

theorem ec27162_8072_1_2230 :
    ∀ {b b' c : Real}, @Eq.{1} Real ec27162_8072_1_1638 ec27162_8072_1_1514 → @Eq.{1} Real b b' → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) ec27162_8072_1_1514 b') c → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) ec27162_8072_1_1638 b) c :=
  @ec27162_8072_1_95 ec27162_8072_1_1638 ec27162_8072_1_1514

theorem ec27162_8072_1_2424 :
    @LT.lt.{0} Real (@Preorder.toLT.{0} Real (@PartialOrder.toPreorder.{0} Real Real.partialOrder)) ec27162_8072_1_279 ec27162_8072_1_1125 :=
  @ec27162_8072_1_1182 ec27162_8072_1_1125 (nat_lit 0) (nat_lit 10) ec27162_8072_1_1171 ec27162_8072_1_1655 ec27162_8072_1_51

theorem ec27162_8072_1_2436 :
    @Eq.{1} Real ec27162_8072_1_1638 (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@Nat.rawCast.{0} Real (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} Real (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Real (@Semiring.toNonAssocSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (nat_lit 10)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) :=
  @ec27162_8072_1_22 ec27162_8072_1_1638 (nat_lit 10) (@ec27162_8072_1_315 ec27162_8072_1_1638 (nat_lit 10) ec27162_8072_1_1078)

theorem ec27162_8072_1_2456 :
    ∀ {b b' c : Real}, @Eq.{1} Real ec27162_8072_1_2211 ec27162_8072_1_1479 → @Eq.{1} Real b b' → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) ec27162_8072_1_1479 b') c → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) ec27162_8072_1_2211 b) c :=
  @ec27162_8072_1_80 ec27162_8072_1_2211 ec27162_8072_1_1479

theorem ec27162_8072_1_2464 :
    ∀ (B : Real) {b b' c : Real}, @Eq.{1} Real (ec27162_8072_1_1532 B) (ec27162_8072_1_2207 B) → @Eq.{1} Real b b' → @Eq.{1} Real (@HSub.hSub.{0, 0, 0} Real Real Real (@instHSub.{0} Real (@SubNegMonoid.toSub.{0} Real (@AddGroup.toSubNegMonoid.{0} Real (@AddGroupWithOne.toAddGroup.{0} Real (@Ring.toAddGroupWithOne.{0} Real (@CommRing.toRing.{0} Real Real.commRing)))))) (ec27162_8072_1_2207 B) b') c → @Eq.{1} Real (@HSub.hSub.{0, 0, 0} Real Real Real (@instHSub.{0} Real (@SubNegMonoid.toSub.{0} Real (@AddGroup.toSubNegMonoid.{0} Real (@AddGroupWithOne.toAddGroup.{0} Real (@Ring.toAddGroupWithOne.{0} Real (@CommRing.toRing.{0} Real Real.commRing)))))) (ec27162_8072_1_1532 B) b) c :=
  fun (B : Real) ↦ @ec27162_8072_1_44 (ec27162_8072_1_1532 B) (ec27162_8072_1_2207 B)

theorem ec27162_8072_1_2510 :
    @Eq.{1} Real (ec27162_8072_1_1209 ec27162_8072_1_563) (@Int.rawCast.{0} Real ec27162_8072_1_248 (Int.negOfNat (nat_lit 10000000000))) :=
  @Mathlib.Meta.NormNum.IsInt.to_raw_eq.{0} Real (ec27162_8072_1_1209 ec27162_8072_1_563) (Int.negOfNat (nat_lit 10000000000)) ec27162_8072_1_248 (@ec27162_8072_1_1175 ec27162_8072_1_595 ec27162_8072_1_563 (Int.negOfNat (nat_lit 9999999990)) (Int.negOfNat (nat_lit 10)) (Int.negOfNat (nat_lit 10000000000)) ec27162_8072_1_1069 (ec27162_8072_1_422 (Int.negOfNat (nat_lit 9999999990))) ec27162_8072_1_581 (@Eq.refl.{1} Int (Int.negOfNat (nat_lit 10000000000))))

theorem ec27162_8072_1_2558 :
    @Eq.{1} Real (ec27162_8072_1_1160 ec27162_8072_1_779) (@Int.rawCast.{0} Real ec27162_8072_1_248 (Int.negOfNat (nat_lit 1))) :=
  @Mathlib.Meta.NormNum.IsInt.to_raw_eq.{0} Real (ec27162_8072_1_1160 ec27162_8072_1_779) (Int.negOfNat (nat_lit 1)) ec27162_8072_1_248 (@ec27162_8072_1_1304 ec27162_8072_1_779 (Int.ofNat (nat_lit 1)) (Int.negOfNat (nat_lit 1)) ec27162_8072_1_1222 ec27162_8072_1_1438 (@Eq.refl.{1} Int (Int.negOfNat (nat_lit 1))))

theorem ec27162_8072_1_2581 :
    @Mathlib.Meta.NormNum.IsNat.{0} Real (@AddGroupWithOne.toAddMonoidWithOne.{0} Real (@Ring.toAddGroupWithOne.{0} Real ec27162_8072_1_248)) (ec27162_8072_1_1272 ec27162_8072_1_563) (nat_lit 0) :=
  @ec27162_8072_1_397 (ec27162_8072_1_1272 ec27162_8072_1_563) (nat_lit 0) (@ec27162_8072_1_1175 ec27162_8072_1_780 ec27162_8072_1_563 (Int.ofNat (nat_lit 10)) (Int.negOfNat (nat_lit 10)) (Int.ofNat (nat_lit 0)) ec27162_8072_1_1069 ec27162_8072_1_1429 ec27162_8072_1_581 ec27162_8072_1_149)

theorem ec27162_8072_1_2582 :
    @Mathlib.Meta.NormNum.IsNat.{0} Real (@AddGroupWithOne.toAddMonoidWithOne.{0} Real (@Ring.toAddGroupWithOne.{0} Real ec27162_8072_1_248)) (ec27162_8072_1_1212 ec27162_8072_1_792) (nat_lit 0) :=
  @ec27162_8072_1_397 (ec27162_8072_1_1212 ec27162_8072_1_792) (nat_lit 0) (@ec27162_8072_1_1175 ec27162_8072_1_573 ec27162_8072_1_792 (Int.negOfNat (nat_lit 10000000000)) (Int.ofNat (nat_lit 10000000000)) (Int.ofNat (nat_lit 0)) ec27162_8072_1_1069 (ec27162_8072_1_422 (Int.negOfNat (nat_lit 10000000000))) (@ec27162_8072_1_415 ec27162_8072_1_792 (nat_lit 10000000000) ec27162_8072_1_781) ec27162_8072_1_149)

theorem ec27162_8072_1_2612 :
    @Eq.{1} Real (ec27162_8072_1_1257 ec27162_8072_1_568) (@Int.rawCast.{0} Real ec27162_8072_1_248 (Int.negOfNat (nat_lit 10))) :=
  @Mathlib.Meta.NormNum.IsInt.to_raw_eq.{0} Real (ec27162_8072_1_1257 ec27162_8072_1_568) (Int.negOfNat (nat_lit 10)) ec27162_8072_1_248 (@ec27162_8072_1_1275 ec27162_8072_1_780 ec27162_8072_1_568 (Int.ofNat (nat_lit 10)) (Int.negOfNat (nat_lit 1)) (Int.negOfNat (nat_lit 10)) ec27162_8072_1_1184 ec27162_8072_1_1429 ec27162_8072_1_558 ec27162_8072_1_156)

theorem ec27162_8072_1_2616 :
    ∀ (B a₁ : Real), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) ec27162_8072_1_790 (ec27162_8072_1_2184 B)) (ec27162_8072_1_2184 B) → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) a₁ ec27162_8072_1_790) (ec27162_8072_1_2184 B)) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) a₁ (ec27162_8072_1_2184 B)) :=
  fun (B : Real) ↦ @ec27162_8072_1_966 (ec27162_8072_1_2184 B) (ec27162_8072_1_2184 B)

theorem ec27162_8072_1_2623 :
    ∀ (B b₁ : Real), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec27162_8072_1_2207 B) ec27162_8072_1_790) (ec27162_8072_1_2207 B) → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec27162_8072_1_2207 B) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) b₁ ec27162_8072_1_790)) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) b₁ (ec27162_8072_1_2207 B)) :=
  fun (B : Real) ↦ @ec27162_8072_1_19 (ec27162_8072_1_2207 B) ec27162_8072_1_790 (ec27162_8072_1_2207 B)

theorem ec27162_8072_1_2645 :
    @LT.lt.{0} Real (@Preorder.toLT.{0} Real (@PartialOrder.toPreorder.{0} Real Real.partialOrder)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@Ring.toSemiring.{0} Real Real.instRing)))) ec27162_8072_1_1128 ec27162_8072_1_1279) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@Ring.toSemiring.{0} Real Real.instRing))))) :=
  @ec27162_8072_1_213 ec27162_8072_1_1279 ec27162_8072_1_1128 (@neg_neg_of_pos.{0} Real Real.instAddCommGroup Real.partialOrder Real.instIsOrderedAddMonoid ec27162_8072_1_941 (@Mathlib.Tactic.Linarith.zero_lt_one.{0} Real Real.semiring Real.partialOrder Real.instIsStrictOrderedRing)) (@ec27162_8072_1_1182 ec27162_8072_1_1128 (nat_lit 0) (nat_lit 9999999990) ec27162_8072_1_1171 (@ec27162_8072_1_315 ec27162_8072_1_1128 (nat_lit 9999999990) ec27162_8072_1_1042) ec27162_8072_1_51)

theorem ec27162_8072_1_2657 :
    @Eq.{1} Real (@Neg.neg.{0} Real (@NegZeroClass.toNeg.{0} Real (@SubNegZeroMonoid.toNegZeroClass.{0} Real (@SubtractionMonoid.toSubNegZeroMonoid.{0} Real (@SubtractionCommMonoid.toSubtractionMonoid.{0} Real (@AddCommGroup.toDivisionAddCommMonoid.{0} Real (@Ring.toAddCommGroup.{0} Real (@CommRing.toRing.{0} Real Real.commRing))))))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real (@CommRing.toCommSemiring.{0} Real Real.commRing))))) ec27162_8072_1_779 ec27162_8072_1_790)) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real (@CommRing.toCommSemiring.{0} Real Real.commRing))))) ec27162_8072_1_568 ec27162_8072_1_790) :=
  @ec27162_8072_1_68 ec27162_8072_1_779 ec27162_8072_1_790 ec27162_8072_1_568 ec27162_8072_1_790 ec27162_8072_1_2558 ec27162_8072_1_115

theorem ec27162_8072_1_2787 :
    ∀ (B : Real), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec27162_8072_1_1805 B) ec27162_8072_1_790) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec27162_8072_1_1840 B) ec27162_8072_1_790)) ec27162_8072_1_790 :=
  fun (B : Real) ↦ @ec27162_8072_1_38 (ec27162_8072_1_1805 B) ec27162_8072_1_790 (ec27162_8072_1_1840 B) ec27162_8072_1_790 ec27162_8072_1_790 (@ec27162_8072_1_118 ec27162_8072_1_568 ec27162_8072_1_779 B ec27162_8072_1_784 (@ec27162_8072_1_397 (ec27162_8072_1_1203 ec27162_8072_1_779) (nat_lit 0) (@ec27162_8072_1_1175 ec27162_8072_1_568 ec27162_8072_1_779 (Int.negOfNat (nat_lit 1)) (Int.ofNat (nat_lit 1)) (Int.ofNat (nat_lit 0)) ec27162_8072_1_1069 ec27162_8072_1_558 ec27162_8072_1_1438 ec27162_8072_1_149))) (ec27162_8072_1_105 ec27162_8072_1_790)

theorem ec27162_8072_1_2900 :
    ∀ (B : Real), @Eq.{1} Real B (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec27162_8072_1_1840 B) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) :=
  fun (B : Real) ↦ @ec27162_8072_1_66 (ec27162_8072_1_1840 B) B ec27162_8072_1_784 ec27162_8072_1_931 (@Eq.mpr.{0} (@Eq.{1} Real (ec27162_8072_1_1840 B) (ec27162_8072_1_1840 B)) (@Eq.{1} Real (ec27162_8072_1_1840 B) (ec27162_8072_1_1840 B)) (@id.{0} (@Eq.{1} Prop (@Eq.{1} Real (ec27162_8072_1_1840 B) (ec27162_8072_1_1840 B)) (@Eq.{1} Real (ec27162_8072_1_1840 B) (ec27162_8072_1_1840 B))) (ec27162_8072_1_1291 (fun (_a : Real) ↦ @Eq.{1} Real (ec27162_8072_1_1840 B) (ec27162_8072_1_1636 B _a)) ec27162_8072_1_1602)) (@Eq.refl.{1} Real (ec27162_8072_1_1840 B)))

theorem ec27162_8072_1_2933 :
    @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) ec27162_8072_1_1635 ec27162_8072_1_1279) ec27162_8072_1_1479 :=
  @ec27162_8072_1_95 ec27162_8072_1_1635 (ec27162_8072_1_837 ec27162_8072_1_761 ec27162_8072_1_790) ec27162_8072_1_1279 ec27162_8072_1_1460 ec27162_8072_1_1479 (@ec27162_8072_1_22 ec27162_8072_1_1635 (nat_lit 9999999990) (@ec27162_8072_1_315 ec27162_8072_1_1635 (nat_lit 9999999990) ec27162_8072_1_1042)) (@Mathlib.Tactic.Ring.Common.neg_congr.{0} Real Real.commRing ec27162_8072_1_941 ec27162_8072_1_1528 ec27162_8072_1_1460 (@ec27162_8072_1_22 ec27162_8072_1_941 (nat_lit 1) (@ec27162_8072_1_315 ec27162_8072_1_941 (nat_lit 1) ec27162_8072_1_341)) ec27162_8072_1_2657) (@ec27162_8072_1_61 ec27162_8072_1_761 ec27162_8072_1_790 ec27162_8072_1_1460 ec27162_8072_1_1479 ec27162_8072_1_790 ec27162_8072_1_1479 (@ec27162_8072_1_77 ec27162_8072_1_761 ec27162_8072_1_568 ec27162_8072_1_790 ec27162_8072_1_595 ec27162_8072_1_790 ec27162_8072_1_1479 (@Mathlib.Meta.NormNum.IsInt.to_raw_eq.{0} Real (ec27162_8072_1_900 ec27162_8072_1_761 ec27162_8072_1_568) (Int.negOfNat (nat_lit 9999999990)) ec27162_8072_1_248 (@ec27162_8072_1_1275 ec27162_8072_1_761 ec27162_8072_1_568 (Int.ofNat (nat_lit 9999999990)) (Int.negOfNat (nat_lit 1)) (Int.negOfNat (nat_lit 9999999990)) ec27162_8072_1_1184 (@ec27162_8072_1_415 ec27162_8072_1_761 (nat_lit 9999999990) (ec27162_8072_1_614 (nat_lit 9999999990))) ec27162_8072_1_558 (@Eq.refl.{1} Int (Int.negOfNat (nat_lit 9999999990))))) (ec27162_8072_1_39 ec27162_8072_1_761) ec27162_8072_1_1548) (ec27162_8072_1_49 ec27162_8072_1_1460) ec27162_8072_1_1548)

theorem ec27162_8072_1_2954 :
    ∀ (B : Real), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) ec27162_8072_1_1117 B) (ec27162_8072_1_2207 B) :=
  fun (B : Real) ↦ @ec27162_8072_1_95 ec27162_8072_1_1117 ec27162_8072_1_1528 B (ec27162_8072_1_2207 B) (ec27162_8072_1_2207 B) (@ec27162_8072_1_22 ec27162_8072_1_1117 (nat_lit 1) ec27162_8072_1_1443) (ec27162_8072_1_2900 B) (@ec27162_8072_1_61 ec27162_8072_1_779 ec27162_8072_1_790 (ec27162_8072_1_2207 B) (ec27162_8072_1_2207 B) ec27162_8072_1_790 (ec27162_8072_1_2207 B) (@ec27162_8072_1_77 ec27162_8072_1_779 (ec27162_8072_1_1840 B) ec27162_8072_1_790 (ec27162_8072_1_1840 B) ec27162_8072_1_790 (ec27162_8072_1_2207 B) (@ec27162_8072_1_34 ec27162_8072_1_779 ec27162_8072_1_779 ec27162_8072_1_779 B ec27162_8072_1_784 (@Mathlib.Meta.NormNum.IsNat.to_raw_eq.{0} Real (ec27162_8072_1_900 ec27162_8072_1_779 ec27162_8072_1_779) (nat_lit 1) ec27162_8072_1_523 (@ec27162_8072_1_1102 ec27162_8072_1_779 ec27162_8072_1_779 (nat_lit 1) (nat_lit 1) (nat_lit 1) ec27162_8072_1_1094 ec27162_8072_1_775 ec27162_8072_1_775 (@Eq.refl.{1} Nat (nat_lit 1))))) (ec27162_8072_1_39 ec27162_8072_1_779) (ec27162_8072_1_2227 B)) (ec27162_8072_1_49 (ec27162_8072_1_2207 B)) (ec27162_8072_1_2227 B))

theorem ec27162_8072_1_4060 :
    ∀ (B T : Real), @LE.le.{0} Real (@Preorder.toLE.{0} Real (@PartialOrder.toPreorder.{0} Real Real.partialOrder)) (ec27162_8072_1_1322 B) T → @LE.le.{0} Real (@Preorder.toLE.{0} Real (@PartialOrder.toPreorder.{0} Real Real.partialOrder)) (@HSub.hSub.{0, 0, 0} Real Real Real (@instHSub.{0} Real (@SubNegMonoid.toSub.{0} Real (@AddGroup.toSubNegMonoid.{0} Real (@AddGroupWithOne.toAddGroup.{0} Real (@Ring.toAddGroupWithOne.{0} Real Real.instRing))))) (ec27162_8072_1_1322 B) T) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@Ring.toSemiring.{0} Real Real.instRing))))) :=
  fun (B T : Real) ↦ @ec27162_8072_1_1445 B T

@[reducible] noncomputable def ec27162_8072_1_4135 :
    Real → Real → Real :=
  fun (T : Real) ↦ ec27162_8072_1_900 (ec27162_8072_1_1024 T ec27162_8072_1_784)

@[reducible] noncomputable def ec27162_8072_1_4140 :
    Real → Real → Real :=
  fun (B T : Real) ↦ ec27162_8072_1_1577 (ec27162_8072_1_1715 B T)

@[reducible] noncomputable def ec27162_8072_1_4143 :
    Real → Real → Real :=
  fun (H T : Real) ↦ ec27162_8072_1_342 T (ec27162_8072_1_939 H)

@[reducible] noncomputable def ec27162_8072_1_4161 :
    Real → Real :=
  fun (T : Real) ↦ ec27162_8072_1_4135 T ec27162_8072_1_779

@[reducible] noncomputable def ec27162_8072_1_4162 :
    Real → Real :=
  fun (T : Real) ↦ ec27162_8072_1_4135 T ec27162_8072_1_563

theorem ec27162_8072_1_4175 :
    ∀ (B T : Real), @LE.le.{0} Real (@Preorder.toLE.{0} Real (@PartialOrder.toPreorder.{0} Real Real.partialOrder)) (ec27162_8072_1_1659 B T) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@Ring.toSemiring.{0} Real Real.instRing))))) → @LT.lt.{0} Real (@Preorder.toLT.{0} Real (@PartialOrder.toPreorder.{0} Real Real.partialOrder)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@Ring.toSemiring.{0} Real Real.instRing))))) ec27162_8072_1_1125 → @LE.le.{0} Real (@Preorder.toLE.{0} Real (@PartialOrder.toPreorder.{0} Real Real.partialOrder)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@Ring.toSemiring.{0} Real Real.instRing)))) ec27162_8072_1_1125 (ec27162_8072_1_1659 B T)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@Ring.toSemiring.{0} Real Real.instRing))))) :=
  fun (B T : Real) ↦ @ec27162_8072_1_238 (ec27162_8072_1_1659 B T) ec27162_8072_1_1125

@[reducible] noncomputable def ec27162_8072_1_4187 :
    Real → Real :=
  fun (T : Real) ↦ ec27162_8072_1_4135 T ec27162_8072_1_780

@[reducible] noncomputable def ec27162_8072_1_4191 :
    Real → Real → Real :=
  fun (T : Real) ↦ ec27162_8072_1_837 (ec27162_8072_1_4187 T)

@[reducible] noncomputable def ec27162_8072_1_4192 :
    Real → Real → Real :=
  fun (T : Real) ↦ ec27162_8072_1_837 (ec27162_8072_1_4162 T)

@[reducible] noncomputable def ec27162_8072_1_4201 :
    Real → Real :=
  fun (T : Real) ↦ ec27162_8072_1_837 (ec27162_8072_1_4161 T) ec27162_8072_1_790

@[reducible] noncomputable def ec27162_8072_1_4216 :
    Real → Real :=
  fun (T : Real) ↦ ec27162_8072_1_4191 T ec27162_8072_1_790

@[reducible] noncomputable def ec27162_8072_1_4219 :
    Real → Real → Real :=
  fun (B T : Real) ↦ ec27162_8072_1_4192 T (ec27162_8072_1_2207 B)

@[reducible] noncomputable def ec27162_8072_1_4220 :
    Real → Real :=
  fun (T : Real) ↦ ec27162_8072_1_1203 (ec27162_8072_1_4201 T)

@[reducible] noncomputable def ec27162_8072_1_4223 :
    Real → Real → Real :=
  fun (B T : Real) ↦ ec27162_8072_1_4191 T (ec27162_8072_1_2184 B)

theorem ec27162_8072_1_4290 :
    ∀ (B T : Real), @LE.le.{0} Real (@Preorder.toLE.{0} Real ec27162_8072_1_26) (ec27162_8072_1_4140 B T) ec27162_8072_1_771 → @LE.le.{0} Real (@Preorder.toLE.{0} Real ec27162_8072_1_26) (ec27162_8072_1_4145 B T) ec27162_8072_1_771 :=
  fun (B T : Real) ↦ @Eq.mp.{0} (@LE.le.{0} Real (@Preorder.toLE.{0} Real ec27162_8072_1_26) (ec27162_8072_1_4140 B T) ec27162_8072_1_771) (@LE.le.{0} Real (@Preorder.toLE.{0} Real ec27162_8072_1_26) (ec27162_8072_1_4145 B T) ec27162_8072_1_771) (@ec27162_8072_1_14 (ec27162_8072_1_4140 B T) (ec27162_8072_1_4145 B T) (fun (_a : Real) ↦ @LE.le.{0} Real (@Preorder.toLE.{0} Real ec27162_8072_1_26) _a ec27162_8072_1_771) (@ec27162_8072_1_1953 B T (ec27162_8072_1_1532 B) (ec27162_8072_1_1563 T) (ec27162_8072_1_2932 B) (@rfl.{1} Real (ec27162_8072_1_1639 T))))

theorem ec27162_8072_1_4293 :
    ∀ (H T : Real), @Eq.{1} Real (ec27162_8072_1_398 H T) (ec27162_8072_1_4053 H T) :=
  fun (H T : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join (ec27162_8072_1_398 H T) (ec27162_8072_1_4053 H T) (ec27162_8072_1_4143 H T) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge H T (ec27162_8072_1_939 H) (ec27162_8072_1_4056 T) (ec27162_8072_1_4143 H T) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single H) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single T) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeR T (ec27162_8072_1_939 H) ec27162_8072_1_276 (ec27162_8072_1_939 H) (ec27162_8072_1_1018 H))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge T H (ec27162_8072_1_4056 T) (ec27162_8072_1_939 H) (ec27162_8072_1_4143 H T) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single T) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single H) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeL T ec27162_8072_1_276 (ec27162_8072_1_939 H) (ec27162_8072_1_939 H) (ec27162_8072_1_962 H)))

theorem ec27162_8072_1_4377 :
    ∀ (B T : Real), @LE.le.{0} Real (@Preorder.toLE.{0} Real ec27162_8072_1_26) (ec27162_8072_1_4140 B T) ec27162_8072_1_771 → @LE.le.{0} Real (@Preorder.toLE.{0} Real ec27162_8072_1_26) (ec27162_8072_1_4145 B T) ec27162_8072_1_771 :=
  fun (B T : Real) ↦ ec27162_8072_1_4290 B T

@[reducible] noncomputable def ec27162_8072_1_4465 :
    Real → Real → Real :=
  fun (H T : Real) ↦ ec27162_8072_1_4190 H T

theorem ec27162_8072_1_4468 :
    ∀ (H T : Real), @Eq.{1} Real (ec27162_8072_1_398 H T) (ec27162_8072_1_4053 H T) :=
  fun (H T : Real) ↦ ec27162_8072_1_4293 H T

theorem ec27162_8072_1_4475 :
    ∀ (B T : Real), @LE.le.{0} Real (@Preorder.toLE.{0} Real (@PartialOrder.toPreorder.{0} Real Real.partialOrder)) (ec27162_8072_1_1659 B T) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@Ring.toSemiring.{0} Real Real.instRing))))) → @LT.lt.{0} Real (@Preorder.toLT.{0} Real (@PartialOrder.toPreorder.{0} Real Real.partialOrder)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@Ring.toSemiring.{0} Real Real.instRing))))) ec27162_8072_1_1125 → @LE.le.{0} Real (@Preorder.toLE.{0} Real (@PartialOrder.toPreorder.{0} Real Real.partialOrder)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@Ring.toSemiring.{0} Real Real.instRing)))) ec27162_8072_1_1125 (ec27162_8072_1_1659 B T)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@Ring.toSemiring.{0} Real Real.instRing))))) :=
  fun (B T : Real) ↦ ec27162_8072_1_4175 B T

@[reducible] noncomputable def ec27162_8072_1_4493 :
    Real → Real → Real :=
  fun (H c : Real) ↦ ec27162_8072_1_4063 H c

theorem ec27162_8072_1_4497 :
    ∀ (B T : Real), @LE.le.{0} Real (@Preorder.toLE.{0} Real (@PartialOrder.toPreorder.{0} Real Real.partialOrder)) (ec27162_8072_1_1322 B) T → @LE.le.{0} Real (@Preorder.toLE.{0} Real (@PartialOrder.toPreorder.{0} Real Real.partialOrder)) (@HSub.hSub.{0, 0, 0} Real Real Real (@instHSub.{0} Real (@SubNegMonoid.toSub.{0} Real (@AddGroup.toSubNegMonoid.{0} Real (@AddGroupWithOne.toAddGroup.{0} Real (@Ring.toAddGroupWithOne.{0} Real Real.instRing))))) (ec27162_8072_1_1322 B) T) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@Ring.toSemiring.{0} Real Real.instRing))))) :=
  fun (B T : Real) ↦ ec27162_8072_1_4060 B T

@[reducible] noncomputable def ec27162_8072_1_4507 :
    Real → Real → Real :=
  fun (H T : Real) ↦ ec27162_8072_1_4180 H T

@[reducible] noncomputable def ec27162_8072_1_4530 :
    Real → Real → Real :=
  fun (H B : Real) ↦ ec27162_8072_1_4108 H B

theorem ec27162_8072_1_4689 :
    ∀ (B T : Real), @LE.le.{0} Real (@Preorder.toLE.{0} Real (@PartialOrder.toPreorder.{0} Real Real.partialOrder)) (ec27162_8072_1_1659 B T) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@Ring.toSemiring.{0} Real Real.instRing))))) → @LT.lt.{0} Real (@Preorder.toLT.{0} Real (@PartialOrder.toPreorder.{0} Real Real.partialOrder)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@Ring.toSemiring.{0} Real Real.instRing))))) ec27162_8072_1_1125 → @LE.le.{0} Real (@Preorder.toLE.{0} Real (@PartialOrder.toPreorder.{0} Real Real.partialOrder)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@Ring.toSemiring.{0} Real Real.instRing)))) ec27162_8072_1_1125 (ec27162_8072_1_1659 B T)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@Ring.toSemiring.{0} Real Real.instRing))))) :=
  fun (B T : Real) ↦ ec27162_8072_1_4475 B T

@[reducible] noncomputable def ec27162_8072_1_4692 :
    Real → Real → Real :=
  fun (H T : Real) ↦ ec27162_8072_1_4507 H T

theorem ec27162_8072_1_4693 :
    ∀ (B T : Real), @LE.le.{0} Real (@Preorder.toLE.{0} Real ec27162_8072_1_26) (ec27162_8072_1_4140 B T) ec27162_8072_1_771 → @LE.le.{0} Real (@Preorder.toLE.{0} Real ec27162_8072_1_26) (ec27162_8072_1_4145 B T) ec27162_8072_1_771 :=
  fun (B T : Real) ↦ ec27162_8072_1_4377 B T

theorem ec27162_8072_1_4711 :
    ∀ (B T : Real), @LE.le.{0} Real (@Preorder.toLE.{0} Real (@PartialOrder.toPreorder.{0} Real Real.partialOrder)) (ec27162_8072_1_1322 B) T → @LE.le.{0} Real (@Preorder.toLE.{0} Real (@PartialOrder.toPreorder.{0} Real Real.partialOrder)) (@HSub.hSub.{0, 0, 0} Real Real Real (@instHSub.{0} Real (@SubNegMonoid.toSub.{0} Real (@AddGroup.toSubNegMonoid.{0} Real (@AddGroupWithOne.toAddGroup.{0} Real (@Ring.toAddGroupWithOne.{0} Real Real.instRing))))) (ec27162_8072_1_1322 B) T) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@Ring.toSemiring.{0} Real Real.instRing))))) :=
  fun (B T : Real) ↦ ec27162_8072_1_4497 B T

theorem ec27162_8072_1_4853 :
    ∀ (H T : Real), @Eq.{1} Real (ec27162_8072_1_398 H T) (ec27162_8072_1_4053 H T) :=
  fun (H T : Real) ↦ ec27162_8072_1_4468 H T

@[reducible] noncomputable def ec27162_8072_1_4858 :
    Real → Real → Real :=
  fun (H c : Real) ↦ ec27162_8072_1_4493 H c

@[reducible] noncomputable def ec27162_8072_1_4863 :
    Real → Real → Real :=
  fun (H B : Real) ↦ ec27162_8072_1_4530 H B

@[reducible] noncomputable def ec27162_8072_1_4869 :
    Real → Real → Real :=
  fun (H T : Real) ↦ ec27162_8072_1_4465 H T

@[reducible] noncomputable def ec27162_8072_1_5000 :
    Real → Real → Real :=
  fun (H c : Real) ↦ ec27162_8072_1_4858 H c

@[reducible] noncomputable def ec27162_8072_1_5067 :
    Real → Real → Real :=
  fun (H T : Real) ↦ ec27162_8072_1_4692 H T

theorem ec27162_8072_1_5100 :
    ∀ (H T : Real), @Eq.{1} Real (ec27162_8072_1_398 H T) (ec27162_8072_1_4053 H T) :=
  fun (H T : Real) ↦ ec27162_8072_1_4853 H T

@[reducible] noncomputable def ec27162_8072_1_5137 :
    Real → Real → Real :=
  fun (H T : Real) ↦ ec27162_8072_1_4869 H T

@[reducible] noncomputable def ec27162_8072_1_5146 :
    Real → Real → Real :=
  fun (H B : Real) ↦ ec27162_8072_1_4863 H B

@[reducible] noncomputable def ec27162_8072_1_5333 :
    Real → Real → Real :=
  fun (H T : Real) ↦ ec27162_8072_1_5137 H T

@[reducible] noncomputable def ec27162_8072_1_5344 :
    Real → Real → Real :=
  fun (H c : Real) ↦ ec27162_8072_1_5000 H c

@[reducible] noncomputable def ec27162_8072_1_5389 :
    Real → Real → Real :=
  fun (H B : Real) ↦ ec27162_8072_1_5146 H B

@[reducible] noncomputable def ec27162_8072_1_5412 :
    Real → Real → Real :=
  fun (H T : Real) ↦ ec27162_8072_1_5067 H T

theorem ec27162_8072_1_5413 :
    ∀ (H T : Real), @Eq.{1} Real (ec27162_8072_1_398 H T) (ec27162_8072_1_4053 H T) :=
  fun (H T : Real) ↦ ec27162_8072_1_5100 H T

@[reducible] noncomputable def ec27162_8072_1_5608 :
    Real → Real → Real :=
  fun (H T : Real) ↦ ec27162_8072_1_5412 H T

theorem ec27162_8072_1_5624 :
    ∀ (H T : Real), @Eq.{1} Real (ec27162_8072_1_398 H T) (ec27162_8072_1_4053 H T) :=
  fun (H T : Real) ↦ ec27162_8072_1_5413 H T

@[reducible] noncomputable def ec27162_8072_1_5666 :
    Real → Real → Real :=
  fun (H B : Real) ↦ ec27162_8072_1_5389 H B

@[reducible] noncomputable def ec27162_8072_1_5732 :
    Real → Real → Real :=
  fun (H T : Real) ↦ ec27162_8072_1_5333 H T

@[reducible] noncomputable def ec27162_8072_1_5749 :
    Real → Real → Real :=
  fun (H c : Real) ↦ ec27162_8072_1_5344 H c

@[reducible] noncomputable def ec27162_8072_1_5912 :
    Real → Real → Real :=
  fun (H c : Real) ↦ ec27162_8072_1_5749 H c

@[reducible] noncomputable def ec27162_8072_1_5914 :
    Real → Real → Real :=
  fun (H T : Real) ↦ ec27162_8072_1_5732 H T

@[reducible] noncomputable def ec27162_8072_1_5918 :
    Real → Real → Real :=
  fun (H B : Real) ↦ ec27162_8072_1_5666 H B

theorem ec27162_8072_1_5922 :
    ∀ (H T : Real), @Eq.{1} Real (ec27162_8072_1_398 H T) (ec27162_8072_1_4053 H T) :=
  fun (H T : Real) ↦ ec27162_8072_1_5624 H T

@[reducible] noncomputable def ec27162_8072_1_5932 :
    Real → Real → Real :=
  fun (H T : Real) ↦ ec27162_8072_1_5608 H T

/-! ## Lift -/

end OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_TransportParameters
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

open Real

@[reducible] noncomputable def ec74239_1292_1_25 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) ec74239_1292_1_1

namespace Setup

variable {P}

@[reducible] noncomputable def ec74239_2838_1_71 :
    Real :=
  @OfNat.ofNat.{0} Real (nat_lit 2) (@instOfNatAtLeastTwo.{0} Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))

end Setup

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end
end


