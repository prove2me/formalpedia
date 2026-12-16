-- Prove2me | Definitions.hex_1d.hex_8d.Def_OAIQ844VE039
-- name    : OAIQ844VE039
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T16:54:09.439528+00:00
-- url     : https://prove2.me/theorems/1d8daf6e-cf4f-5169-9fa1-2fa33247b85b
-- title:
--   Definitions bundle OAIQ844VE039 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 1082 declarations of OpenAI's Lean: 880 definitions and 202 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels.ec56481_3462_1_15`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels.ec56481_3462_1_42`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels.ec56481_3462_1_6`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels.ec56481_3462_1_7`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels.ec56481_3462_1_70`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels.ec56481_3462_1_8`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels.ec56481_3462_1_9`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels.ec56481_4011_1_10`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels.ec56481_4011_1_19`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels.ec56481_4011_1_46`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels.ec56481_4011_1_6`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels.ec56481_4011_1_7`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels.ec56481_4011_1_74`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels.ec56481_4011_1_9`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels.ec56481_4104_1_132`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels.ec56481_4104_1_143`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels.ec56481_4104_1_147`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels.ec56481_4104_1_148`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels.ec56481_4104_1_162`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels.ec56481_4104_1_19`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels.ec56481_4104_1_36`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels.ec56481_4104_1_38`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels.ec56481_4104_1_58`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels.ec56481_4104_1_60`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec26791_1024_1_0`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec26791_1024_1_1`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec26791_1024_1_10`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec26791_1024_1_100`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec26791_1024_1_101`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec26791_1024_1_103`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec26791_1024_1_104`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec26791_1024_1_105`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec26791_1024_1_107`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec26791_1024_1_108`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec26791_1024_1_109`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec26791_1024_1_11`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec26791_1024_1_110`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec26791_1024_1_111`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec26791_1024_1_112`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec26791_1024_1_113` and 840 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Obstruction_CongruenceCorrection`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/CongruenceCorrection.lean), [`EffectiveVojta_Obstruction_CongruentLabels`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/CongruentLabels.lean), [`EffectiveVojta_Obstruction_ElementaryTransport`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/ElementaryTransport.lean), [`EffectiveVojta_Obstruction_HermiteCost`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/HermiteCost.lean), [`EffectiveVojta_Obstruction_NetworkExistence`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/NetworkExistence.lean), [`EffectiveVojta_Obstruction_PaddedPath`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/PaddedPath.lean), [`EffectiveVojta_Obstruction_ProbeScales`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/ProbeScales.lean), [`EffectiveVojta_Obstruction_SimulationPrimes`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/SimulationPrimes.lean), [`EffectiveVojta_Obstruction_SmallMasks`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/SmallMasks.lean), [`EffectiveVojta_Obstruction_TranslationPath`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/TranslationPath.lean), [`EffectiveVojta_Obstruction_TransportSchedule`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/TransportSchedule.lean), [`Transcendence_Arith_Scl_Rules`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Arith/Scl/Rules.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE007`, `OAIQ844VE008`, `OAIQ844VE010`, `OAIQ844VE012`, `OAIQ844VE014` and `OAIQ844VE015` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE061`, `OAIQ844VE062`, `OAIQ844VE068`, `OAIQ844VE070`, `OAIQ844VE071` and `OAIQ844VE072`.
-- source:
--   OpenAI, Vojta's conjecture and strong Bombieri-Lang, OpenAI Math Release, December 11, 2026, https://github.com/openai/math (result family 383; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/NumberTheory at commit 0a7d702

import Lean
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Algebra.Group.Pointwise.Set.ListOfFn
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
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
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.List.Nodup
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.Units
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.OrderOfElement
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
import Mathlib.NumberTheory.Chebyshev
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
import Mathlib.RingTheory.WittVector.Teichmuller
import Mathlib.RingTheory.WittVector.Truncated
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_fb.hex_1c.Def_OAIQ844VE007
import Definitions.hex_23.hex_da.Def_OAIQ844VE008
import Definitions.hex_69.hex_ad.Def_OAIQ844VE010
import Definitions.hex_07.hex_bf.Def_OAIQ844VE012
import Definitions.hex_5d.hex_dd.Def_OAIQ844VE014
import Definitions.hex_1a.hex_b2.Def_OAIQ844VE015

section
-- module Solutions.OAIQ844VE.Transcendence_Arith_Scl_Rules
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Inference rules for `scl`

First the log-linear rules, then some for asymptotics. Finally define
the shared metavocabulary for the solver (`Pf`, `Rule`, `Edges`, `LP`).

We use a single logarithm `L` globally within a problem. It transforms
products into sums; we choose its scale (base 2 or natural) according to
the input. Like Mathlib's logarithm, it is even and zero at zero.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith.Scl.Rules

variable {b : Bool} {x y : ℝ}

-- The shape of the following lemmas is used by a light-weight rule parser.
section

/-! ## Rational scaling
A compact path for literals and multiplications/divisions by them.
We do not aim to normalize arbitrary numerical expressions.
-/

/-- The two here may be a defeq cast form. -/
theorem npowTwo (x : ℝ) (n : ℕ) (e : x = 2) :
    0 < x ^ n ∧ L true (x ^ n) = n := by
  rw [e, npowLog]
  norm_num [L_eq, den]

end
end OAI.NumberTheory.Transcendence.Arith.Scl.Rules
end

/-!
# More inference rules: asymptotics

At a generic point, event hypotheses can be used directly, and
a function tending to +infinity can beat any finite collection of
terms in the outer context—even after taking logs any fixed number
of times. We use a common threshold `t` enveloping such terms.
-/

/-!
# Proof-producing linear solver interface

Compiles simplex oracle certificates into Lean proofs using Pack.
-/
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_HermiteCost
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Bounds on Hermite transport after congruence correction

At interpolation parameter `f` the jet length is about `f^5 * q`.
The resulting normalized leakage, including the correction, is at
most `f^4`. The target shifts have absolute value at most `exp (f^100 * H)`.
The helpers use smaller shifts, of log size at most `span P 360`.
The row sums of each corrected matrix have log size at most `f^4`
times the rate at its label.

The uncorrected estimate is `ABC.Transport.Hermite.Fits.good`.
-/

noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport

open Real

open Filter

variable {f : ℝ}
  {m ν : ℕ}

theorem ec85815_3236_1_13 :
    ∀ (f : Real) (n : Nat), @Eq.{1} Bool (Nat.ble (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) f → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) f n)) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) f → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) f n)) (And (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) f n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false f))) (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) f → @LE.le.{0} Real Real.instLE f (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) f n) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))))) :=
  fun (f : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.false f

@[reducible] noncomputable def ec85815_3236_1_103 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec85815_3236_1_62

@[reducible] noncomputable def ec85815_3236_1_104 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec85815_3236_1_62

@[reducible] noncomputable def ec85815_3236_1_105 :
    Real :=
  ec85815_3236_1_18 ec85815_3236_1_52

theorem ec85815_3236_1_136 :
    ∀ (f : Real), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) f → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) f ec85815_3236_1_49)) (And (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) f ec85815_3236_1_49)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec85815_3236_1_49 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false f))) (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) f → @LE.le.{0} Real Real.instLE f (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) f ec85815_3236_1_49) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)))) :=
  fun (f : Real) ↦ (ec85815_3236_1_13 f ec85815_3236_1_49 (@Eq.refl.{1} Bool Bool.true)).2

theorem ec85815_3236_1_137 :
    ∀ (f : Real), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) f → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) f ec85815_3236_1_54)) (And (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) f ec85815_3236_1_54)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec85815_3236_1_54 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false f))) (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) f → @LE.le.{0} Real Real.instLE f (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) f ec85815_3236_1_54) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)))) :=
  fun (f : Real) ↦ (ec85815_3236_1_13 f ec85815_3236_1_54 (@Eq.refl.{1} Bool Bool.true)).2

theorem ec85815_3236_1_139 :
    ∀ (f : Real), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) f → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) f ec85815_3236_1_49) :=
  fun (f : Real) ↦ (ec85815_3236_1_136 f).1

theorem ec85815_3236_1_140 :
    @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 1000000) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 15625) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.false (nat_lit 1000000) (nat_lit 6) (nat_lit 2) (nat_lit 15625) (@Eq.refl.{1} Bool Bool.true) (@Eq.refl.{1} Bool Bool.true)

theorem ec85815_3236_1_145 :
    ∀ (f : Real), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) f ec85815_3236_1_49)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec85815_3236_1_49 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false f)) :=
  fun (f : Real) ↦ (ec85815_3236_1_136 f).2.1

theorem ec85815_3236_1_177 :
    ∀ (f : Real), @Eq.{1} Real (ec85815_3236_1_168 f) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_3236_1_168 f) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne))) :=
  fun (f : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec85815_3236_1_168 f)

theorem ec85815_3236_1_216 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@Nat.cast.{0} Real Real.instNatCast ec85815_3236_1_212) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) Bool.false ec85815_3236_1_212 (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat ec85815_3236_1_212

@[reducible] noncomputable def ec85815_3236_1_254 :
    Real → Real :=
  fun (f : Real) ↦ ec85815_3236_1_230 f ec85815_3236_1_62

theorem ec85815_3236_1_345 :
    @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec85815_3236_1_232) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 1000000) (nat_lit 1)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.liftUnit Bool.false ec85815_3236_1_232 Bool.false (nat_lit 1000000) (nat_lit 1) ec85815_3236_1_216

theorem ec85815_4058_1_6 :
    ∀ (f : Real) (n : Nat), @Eq.{1} Bool (Nat.ble (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) f → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) f n)) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) f → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) f n)) (And (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) f n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false f))) (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) f → @LE.le.{0} Real Real.instLE f (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) f n) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))))) :=
  fun (f : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.false f

@[reducible] noncomputable def ec85815_4058_1_71 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec85815_4058_1_57

theorem ec85815_4058_1_90 :
    ∀ (f : Real), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) f → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) f ec85815_4058_1_34)) (And (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) f ec85815_4058_1_34)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec85815_4058_1_34 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false f))) (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) f → @LE.le.{0} Real Real.instLE f (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) f ec85815_4058_1_34) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)))) :=
  fun (f : Real) ↦ (ec85815_4058_1_6 f ec85815_4058_1_34 (@Eq.refl.{1} Bool Bool.true)).2

theorem ec85815_4058_1_125 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@Nat.cast.{0} Real Real.instNatCast ec85815_4058_1_121) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) Bool.false ec85815_4058_1_121 (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat ec85815_4058_1_121

@[reducible] noncomputable def ec85815_4452_1_11 :
    Real → Real :=
  fun (D : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) D

theorem ec85815_4452_1_20 :
    ∀ (f : Real) (n : Nat), @Eq.{1} Bool (Nat.ble (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) f → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) f n)) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) f → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) f n)) (And (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) f n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false f))) (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) f → @LE.le.{0} Real Real.instLE f (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) f n) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))))) :=
  fun (f : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.false f

@[reducible] noncomputable def ec85815_4452_1_188 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 263925) ec85815_4452_1_111

@[reducible] noncomputable def ec85815_4452_1_190 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 20493) ec85815_4452_1_111

@[reducible] noncomputable def ec85815_4452_1_191 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 61479) ec85815_4452_1_111

@[reducible] noncomputable def ec85815_4452_1_193 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec85815_4452_1_111

@[reducible] noncomputable def ec85815_4452_1_196 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3519) ec85815_4452_1_111

@[reducible] noncomputable def ec85815_4452_1_197 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec85815_4452_1_111

@[reducible] noncomputable def ec85815_4452_1_199 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 7) ec85815_4452_1_111

@[reducible] noncomputable def ec85815_4452_1_200 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec85815_4452_1_111

@[reducible] noncomputable def ec85815_4452_1_202 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec85815_4452_1_111

@[reducible] noncomputable def ec85815_4452_1_208 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18446744073709551616) ec85815_4452_1_111

@[reducible] noncomputable def ec85815_4452_1_278 :
    Int → Real :=
  fun (t : Int) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec85815_4452_1_207 t)

theorem ec85815_4452_1_328 :
    ∀ (f : Real), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) f → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) f ec85815_4452_1_94)) (And (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) f ec85815_4452_1_94)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec85815_4452_1_94 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false f))) (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) f → @LE.le.{0} Real Real.instLE f (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) f ec85815_4452_1_94) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)))) :=
  fun (f : Real) ↦ (ec85815_4452_1_20 f ec85815_4452_1_94 (@Eq.refl.{1} Bool Bool.true)).2

theorem ec85815_4452_1_329 :
    ∀ (f : Real), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) f → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) f ec85815_4452_1_80)) (And (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) f ec85815_4452_1_80)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec85815_4452_1_80 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false f))) (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) f → @LE.le.{0} Real Real.instLE f (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) f ec85815_4452_1_80) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)))) :=
  fun (f : Real) ↦ (ec85815_4452_1_20 f ec85815_4452_1_80 (@Eq.refl.{1} Bool Bool.true)).2

@[reducible] noncomputable def ec85815_4452_1_468 :
    Real → Real :=
  fun (f : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000) (ec85815_4452_1_453 f)

theorem ec85815_4452_1_483 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@Nat.cast.{0} Real Real.instNatCast ec85815_4452_1_464) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) Bool.false ec85815_4452_1_464 (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat ec85815_4452_1_464

@[reducible] noncomputable def ec85815_4452_1_490 :
    Nat → Real :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec85815_4452_1_415 (ec85815_4452_1_57 m)

theorem ec85815_4452_1_576 :
    @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (nat_lit 0) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) ec85815_4452_1_415) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 2) ec85815_4452_1_111)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec85815_4452_1_415 ec85815_4452_1_111 Bool.false (nat_lit 2) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 2))

@[reducible] noncomputable def ec85815_4452_1_578 :
    Nat → Real → Real :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_4452_1_569 m)

@[reducible] noncomputable def ec85815_4452_1_661 :
    Nat → Int → Real :=
  fun (m : Nat) (t : Int) ↦ ec85815_4452_1_578 m (ec85815_4452_1_207 t)

theorem ec85815_4452_1_768 :
    ∀ (f : Real), @Eq.{1} Real (ec85815_4452_1_755 f) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_4452_1_755 f) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne))) :=
  fun (f : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec85815_4452_1_755 f)

theorem ec85815_4452_1_867 :
    ∀ (f : Real), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) (ec85815_4452_1_863 f)) (ec85815_4452_1_863 f) :=
  fun (f : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.left (ec85815_4452_1_863 f)

theorem ec85815_4452_1_870 :
    ∀ (f : Real), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_4452_1_863 f) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne))) (ec85815_4452_1_863 f) :=
  fun (f : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.right (ec85815_4452_1_863 f)

@[reducible] noncomputable def ec85815_4452_1_1827 :
    Nat → Int → Real :=
  fun (m : Nat) (t : Int) ↦ ec85815_4452_1_734 m t

theorem ec85815_4452_1_1847 :
    ∀ (m : Nat) (t : Int) (D : Real), Not (@LE.le.{0} Real Real.instLE (ec85815_4452_1_744 m t) (ec85815_4452_1_530 D)) → @LT.lt.{0} Real Real.instLT (ec85815_4452_1_530 D) (ec85815_4452_1_744 m t) :=
  fun (m : Nat) (t : Int) (D : Real) (h : Not (@LE.le.{0} Real Real.instLE (ec85815_4452_1_744 m t) (ec85815_4452_1_530 D))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe (ec85815_4452_1_744 m t) (ec85815_4452_1_530 D) h

@[reducible] noncomputable def ec85815_4452_1_1854 :
    Real → Real → Real :=
  fun (f D : Real) ↦ ec85815_4452_1_909 f D

theorem ec85815_4825_1_18 :
    ∀ (f : Real) (n : Nat), @Eq.{1} Bool (Nat.ble (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) f → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) f n)) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) f → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) f n)) (And (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) f n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false f))) (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) f → @LE.le.{0} Real Real.instLE f (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) f n) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))))) :=
  fun (f : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.false f

@[reducible] noncomputable def ec85815_4825_1_72 :
    Real :=
  ec85815_4825_1_19 ec85815_4825_1_39

@[reducible] noncomputable def ec85815_4825_1_73 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec85815_4825_1_53

@[reducible] noncomputable def ec85815_4825_1_74 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000000) ec85815_4825_1_53

@[reducible] noncomputable def ec85815_4825_1_75 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec85815_4825_1_53

theorem ec85815_4825_1_99 :
    ∀ (f : Real), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) f → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) f ec85815_4825_1_46)) (And (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) f ec85815_4825_1_46)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec85815_4825_1_46 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false f))) (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) f → @LE.le.{0} Real Real.instLE f (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) f ec85815_4825_1_46) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)))) :=
  fun (f : Real) ↦ (ec85815_4825_1_18 f ec85815_4825_1_46 (@Eq.refl.{1} Bool Bool.true)).2

theorem ec85815_4825_1_100 :
    ∀ (f : Real), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) f → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) f ec85815_4825_1_41)) (And (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) f ec85815_4825_1_41)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec85815_4825_1_41 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false f))) (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) f → @LE.le.{0} Real Real.instLE f (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) f ec85815_4825_1_41) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)))) :=
  fun (f : Real) ↦ (ec85815_4825_1_18 f ec85815_4825_1_41 (@Eq.refl.{1} Bool Bool.true)).2

theorem ec85815_4825_1_101 :
    ∀ (f : Real), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) f → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) f ec85815_4825_1_38)) (And (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) f ec85815_4825_1_38)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec85815_4825_1_38 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false f))) (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) f → @LE.le.{0} Real Real.instLE f (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) f ec85815_4825_1_38) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)))) :=
  fun (f : Real) ↦ (ec85815_4825_1_18 f ec85815_4825_1_38 (@Eq.refl.{1} Bool Bool.true)).2

theorem ec85815_4825_1_103 :
    ∀ (f : Real), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) f → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) f ec85815_4825_1_46) :=
  fun (f : Real) ↦ (ec85815_4825_1_99 f).1

theorem ec85815_4825_1_106 :
    @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 1000000) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 15625) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.false (nat_lit 1000000) (nat_lit 6) (nat_lit 2) (nat_lit 15625) (@Eq.refl.{1} Bool Bool.true) (@Eq.refl.{1} Bool Bool.true)

theorem ec85815_4825_1_108 :
    ∀ (f : Real), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) f ec85815_4825_1_46)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec85815_4825_1_46 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false f)) :=
  fun (f : Real) ↦ (ec85815_4825_1_99 f).2.1

theorem ec85815_4825_1_165 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@Nat.cast.{0} Real Real.instNatCast ec85815_4825_1_154) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) Bool.false ec85815_4825_1_154 (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat ec85815_4825_1_154

theorem ec85815_4825_1_274 :
    @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec85815_4825_1_177) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 1000000) (nat_lit 1)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.liftUnit Bool.false ec85815_4825_1_177 Bool.false (nat_lit 1000000) (nat_lit 1) ec85815_4825_1_165

theorem ec85815_4825_1_289 :
    @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (nat_lit 0) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) ec85815_4825_1_177) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 1000000) ec85815_4825_1_53)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec85815_4825_1_177 ec85815_4825_1_53 Bool.false (nat_lit 1000000) (nat_lit 0) ec85815_4825_1_165

@[reducible] noncomputable def ec85815_5235_1_36 :
    Real :=
  ec85815_5235_1_1 ec85815_5235_1_21

@[reducible] noncomputable def ec85815_5235_1_37 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec85815_5235_1_30

theorem ec85815_5235_1_62 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@Nat.cast.{0} Real Real.instNatCast ec85815_5235_1_58) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) Bool.false ec85815_5235_1_58 (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat ec85815_5235_1_58

theorem ec85815_5526_1_53 :
    ∀ (m ν : Nat), @Eq.{1} Real (@Nat.cast.{0} Real Real.instNatCast (@HMul.hMul.{0, 0, 0} Nat Nat Nat (@instHMul.{0} Nat instMulNat) m ν)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@Nat.cast.{0} Real Real.instNatCast m) (@Nat.cast.{0} Real Real.instNatCast ν)) :=
  fun (m ν : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_mul m ν

@[reducible] noncomputable def ec85815_5526_1_190 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 20493) ec85815_5526_1_134

@[reducible] noncomputable def ec85815_5526_1_197 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec85815_5526_1_134

@[reducible] noncomputable def ec85815_5526_1_218 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 61479) ec85815_5526_1_134

theorem ec85815_5526_1_370 :
    @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 1000000) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 15625) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.false (nat_lit 1000000) (nat_lit 6) (nat_lit 2) (nat_lit 15625) (@Eq.refl.{1} Bool Bool.true) (@Eq.refl.{1} Bool Bool.true)

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_SmallMasks
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Small representatives of integral masks

At a helper the least residues modulo `ℓ^s` and the entries of
masks in the initial box are bounded by `exp (span P 385)`.
-/

section

namespace OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport

open Real (exp log)

@[reducible] noncomputable def ec98142_758_1_37 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec98142_758_1_28

theorem ec98142_758_1_63 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@Nat.cast.{0} Real Real.instNatCast ec98142_758_1_60) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) Bool.false ec98142_758_1_60 (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat ec98142_758_1_60

@[reducible] noncomputable def ec98142_1129_1_85 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec98142_1129_1_56

@[reducible] noncomputable def ec98142_1129_1_90 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3519) ec98142_1129_1_56

@[reducible] noncomputable def ec98142_1129_1_92 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 7) ec98142_1129_1_56

@[reducible] noncomputable def ec98142_1129_1_97 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 263925) ec98142_1129_1_56

@[reducible] noncomputable def ec98142_1129_1_98 :
    Int :=
  ec98142_1129_1_13 ec98142_1129_1_31

@[reducible] noncomputable def ec98142_1129_1_199 :
    Int :=
  ec98142_1129_1_127 ec98142_1129_1_31

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_CongruenceCorrection
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Congruence correction on a padded list

For small masks `x` and `y` congruent modulo `ℓ^s`, we transport each
`g * x` to `g * y` as `g` ranges over the repeated box. The matrix reduces
to the identity modulo `ℓ^b`.

Write `x⁻¹ * y` as a bounded word in elementary shifts divisible by `ℓ`,
using `ABC.Effective.Fold.Tiny.word`. Correct each shift by Hermite
interpolation and conjugate the correction by the permutation matching
the node offsets. Conjugation preserves the identity reduction. Applying
it again when composing the corrections avoids bounding prefixes of the word.
-/

noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport

open scoped Pointwise
open Real (exp)

/-! ## Batching and composition -/

/-! ## The padded list -/

@[reducible] noncomputable def ec47247_6950_1_136 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 20493) ec47247_6950_1_102

@[reducible] noncomputable def ec47247_6950_1_138 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18446744073709551616) ec47247_6950_1_102

@[reducible] noncomputable def ec47247_6950_1_139 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2110567) ec47247_6950_1_102

@[reducible] noncomputable def ec47247_6950_1_140 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 7) ec47247_6950_1_102

@[reducible] noncomputable def ec47247_6950_1_142 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 269104000) ec47247_6950_1_102

@[reducible] noncomputable def ec47247_6950_1_147 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec47247_6950_1_102

@[reducible] noncomputable def ec47247_6950_1_149 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 833) ec47247_6950_1_102

@[reducible] noncomputable def ec47247_6950_1_156 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 61479) ec47247_6950_1_102

@[reducible] noncomputable def ec47247_6950_1_160 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec47247_6950_1_102

@[reducible] noncomputable def ec47247_6950_1_162 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3519) ec47247_6950_1_102

@[reducible] noncomputable def ec47247_6950_1_165 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 263925) ec47247_6950_1_102

@[reducible] noncomputable def ec47247_6950_1_173 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec47247_6950_1_149

@[reducible] noncomputable def ec47247_6950_1_181 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec47247_6950_1_142

theorem ec47247_6950_1_292 :
    @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 1000000) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 15625) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.false (nat_lit 1000000) (nat_lit 6) (nat_lit 2) (nat_lit 15625) (@Eq.refl.{1} Bool Bool.true) (@Eq.refl.{1} Bool Bool.true)

theorem ec47247_6950_1_436 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@Nat.cast.{0} Real Real.instNatCast ec47247_6950_1_418) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) Bool.false ec47247_6950_1_418 (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat ec47247_6950_1_418

theorem ec47247_6950_1_663 :
    @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec47247_6950_1_457) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 1000000) (nat_lit 1)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.liftUnit Bool.false ec47247_6950_1_457 Bool.false (nat_lit 1000000) (nat_lit 1) ec47247_6950_1_436

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_ProbeScales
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

@[reducible] noncomputable def ec26791_1024_1_0 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23164) (nat_lit 1)

@[reducible] noncomputable def ec26791_1024_1_1 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35064) (nat_lit 1)

@[reducible] noncomputable def ec26791_1024_1_2 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17512) (nat_lit 1)

@[reducible] noncomputable def ec26791_1024_1_4 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) (nat_lit 1)

@[reducible] noncomputable def ec26791_1024_1_6 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4515840) (nat_lit 1)

@[reducible] noncomputable def ec26791_1024_1_7 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18044) (nat_lit 1)

@[reducible] noncomputable def ec26791_1024_1_8 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5784) (nat_lit 1)

@[reducible] noncomputable def ec26791_1024_1_10 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9012) (nat_lit 1)

@[reducible] noncomputable def ec26791_1024_1_11 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11572) (nat_lit 1)

@[reducible] noncomputable def ec26791_1024_1_12 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) (nat_lit 1)

@[reducible] noncomputable def ec26791_1024_1_13 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 2) (nat_lit 1)

@[reducible] noncomputable def ec26791_1024_1_14 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 5) (nat_lit 1)

@[reducible] noncomputable def ec26791_1024_1_16 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 9765625) (nat_lit 1)

@[reducible] noncomputable def ec26791_1024_1_17 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 10000000000) (nat_lit 1)

@[reducible] noncomputable def ec26791_1024_1_18 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18044) ec26791_1024_1_7 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18044) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18044) ec26791_1024_1_7) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18044) ec26791_1024_1_7

@[reducible] noncomputable def ec26791_1024_1_19 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17512) ec26791_1024_1_2

@[reducible] noncomputable def ec26791_1024_1_21 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) ec26791_1024_1_4

@[reducible] noncomputable def ec26791_1024_1_22 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9012) ec26791_1024_1_10 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9012) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9012) ec26791_1024_1_10) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9012) ec26791_1024_1_10

@[reducible] noncomputable def ec26791_1024_1_24 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4515840) ec26791_1024_1_6

@[reducible] noncomputable def ec26791_1024_1_25 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) ec26791_1024_1_12

@[reducible] noncomputable def ec26791_1024_1_26 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5784) ec26791_1024_1_8

@[reducible] noncomputable def ec26791_1024_1_27 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18044) ec26791_1024_1_7

@[reducible] noncomputable def ec26791_1024_1_28 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35064) ec26791_1024_1_1

@[reducible] noncomputable def ec26791_1024_1_29 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23164) ec26791_1024_1_0

@[reducible] noncomputable def ec26791_1024_1_30 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9012) ec26791_1024_1_10

@[reducible] noncomputable def ec26791_1024_1_31 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11572) ec26791_1024_1_11

@[reducible] noncomputable def ec26791_1024_1_32 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec26791_1024_1_14

@[reducible] noncomputable def ec26791_1024_1_33 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec26791_1024_1_21

@[reducible] noncomputable def ec26791_1024_1_34 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 128) ec26791_1024_1_14

@[reducible] noncomputable def ec26791_1024_1_35 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec26791_1024_1_21

@[reducible] noncomputable def ec26791_1024_1_36 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 128) ec26791_1024_1_17

@[reducible] noncomputable def ec26791_1024_1_37 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64) ec26791_1024_1_16

@[reducible] noncomputable def ec26791_1024_1_40 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec26791_1024_1_13

@[reducible] noncomputable def ec26791_1024_1_41 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64) ec26791_1024_1_17

@[reducible] noncomputable def ec26791_1024_1_42 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 128) ec26791_1024_1_16

@[reducible] noncomputable def ec26791_1024_1_43 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec26791_1024_1_14

@[reducible] noncomputable def ec26791_1024_1_44 :
    Nat :=
  ec26791_1024_1_35 (nat_lit 1)

@[reducible] noncomputable def ec26791_1024_1_45 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35064) ec26791_1024_1_28

@[reducible] noncomputable def ec26791_1024_1_46 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17512) ec26791_1024_1_19

@[reducible] noncomputable def ec26791_1024_1_47 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23164) ec26791_1024_1_29

@[reducible] noncomputable def ec26791_1024_1_48 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5784) ec26791_1024_1_26

@[reducible] noncomputable def ec26791_1024_1_49 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) ec26791_1024_1_25

@[reducible] noncomputable def ec26791_1024_1_50 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4515840) ec26791_1024_1_24

@[reducible] noncomputable def ec26791_1024_1_51 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18044) ec26791_1024_1_27 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18044) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18044) ec26791_1024_1_27) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18044) ec26791_1024_1_27

@[reducible] noncomputable def ec26791_1024_1_52 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18044) ec26791_1024_1_27

@[reducible] noncomputable def ec26791_1024_1_53 :
    Nat :=
  ec26791_1024_1_33 (nat_lit 1)

@[reducible] noncomputable def ec26791_1024_1_54 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11572) ec26791_1024_1_31

@[reducible] noncomputable def ec26791_1024_1_55 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9012) ec26791_1024_1_30

@[reducible] noncomputable def ec26791_1024_1_56 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9012) ec26791_1024_1_30 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9012) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9012) ec26791_1024_1_30) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9012) ec26791_1024_1_30

@[reducible] noncomputable def ec26791_1024_1_57 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4255) ec26791_1024_1_38

@[reducible] noncomputable def ec26791_1024_1_58 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2975) ec26791_1024_1_38

@[reducible] noncomputable def ec26791_1024_1_59 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec26791_1024_1_50

@[reducible] noncomputable def ec26791_1024_1_60 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec26791_1024_1_48

@[reducible] noncomputable def ec26791_1024_1_61 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec26791_1024_1_46

@[reducible] noncomputable def ec26791_1024_1_62 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 297) ec26791_1024_1_38

@[reducible] noncomputable def ec26791_1024_1_63 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec26791_1024_1_45

@[reducible] noncomputable def ec26791_1024_1_64 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec26791_1024_1_52

@[reducible] noncomputable def ec26791_1024_1_65 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec26791_1024_1_55

@[reducible] noncomputable def ec26791_1024_1_66 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec26791_1024_1_49

@[reducible] noncomputable def ec26791_1024_1_67 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2125) ec26791_1024_1_38

@[reducible] noncomputable def ec26791_1024_1_68 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec26791_1024_1_48

@[reducible] noncomputable def ec26791_1024_1_69 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec26791_1024_1_50

@[reducible] noncomputable def ec26791_1024_1_71 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec26791_1024_1_45

@[reducible] noncomputable def ec26791_1024_1_72 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec26791_1024_1_55

@[reducible] noncomputable def ec26791_1024_1_73 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 595) ec26791_1024_1_38

@[reducible] noncomputable def ec26791_1024_1_74 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1485) ec26791_1024_1_38

@[reducible] noncomputable def ec26791_1024_1_75 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec26791_1024_1_49

@[reducible] noncomputable def ec26791_1024_1_76 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec26791_1024_1_52

@[reducible] noncomputable def ec26791_1024_1_77 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec26791_1024_1_46

theorem ec26791_1024_1_78 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9012) ec26791_1024_1_55) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9012) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9012) ec26791_1024_1_55 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9012) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9012) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9012) ec26791_1024_1_55 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec26791_1024_1_55 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 9012) ec26791_1024_1_55

@[reducible] noncomputable def ec26791_1024_1_79 :
    Nat :=
  ec26791_1024_1_63 (nat_lit 1)

theorem ec26791_1024_1_80 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18044) ec26791_1024_1_52) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18044) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18044) ec26791_1024_1_52 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18044) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18044) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18044) ec26791_1024_1_52 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec26791_1024_1_52 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 18044) ec26791_1024_1_52

@[reducible] noncomputable def ec26791_1024_1_81 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23164) ec26791_1024_1_47

@[reducible] noncomputable def ec26791_1024_1_82 :
    Nat :=
  Nat.mul (nat_lit 10000000000) ec26791_1024_1_53

@[reducible] noncomputable def ec26791_1024_1_83 :
    Nat :=
  Nat.add (nat_lit 0) ec26791_1024_1_44

theorem ec26791_1024_1_84 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18044) ec26791_1024_1_52) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18044) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18044) ec26791_1024_1_52 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18044) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18044) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18044) ec26791_1024_1_52 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec26791_1024_1_52 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 18044) ec26791_1024_1_52

@[reducible] noncomputable def ec26791_1024_1_85 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9012) ec26791_1024_1_55 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9012) ec26791_1024_1_55

@[reducible] noncomputable def ec26791_1024_1_86 :
    Nat :=
  ec26791_1024_1_60 (nat_lit 1)

@[reducible] noncomputable def ec26791_1024_1_87 :
    Nat :=
  ec26791_1024_1_59 (nat_lit 1)

@[reducible] noncomputable def ec26791_1024_1_88 :
    Nat :=
  ec26791_1024_1_72 (nat_lit 1)

theorem ec26791_1024_1_89 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9012) ec26791_1024_1_55) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9012) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9012) ec26791_1024_1_55 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9012) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9012) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9012) ec26791_1024_1_55 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 9012) ec26791_1024_1_55

@[reducible] noncomputable def ec26791_1024_1_90 :
    Nat :=
  ec26791_1024_1_35 ec26791_1024_1_4

@[reducible] noncomputable def ec26791_1024_1_91 :
    Nat :=
  ec26791_1024_1_65 (nat_lit 1)

theorem ec26791_1024_1_92 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18044) ec26791_1024_1_52), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18044) ec26791_1024_1_52 s ec26791_1024_1_52 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 18044) ec26791_1024_1_52

@[reducible] noncomputable def ec26791_1024_1_93 :
    Nat :=
  ec26791_1024_1_61 (nat_lit 1)

@[reducible] noncomputable def ec26791_1024_1_94 :
    Nat :=
  ec26791_1024_1_68 (nat_lit 1)

@[reducible] noncomputable def ec26791_1024_1_95 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11572) ec26791_1024_1_54

theorem ec26791_1024_1_96 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9012) ec26791_1024_1_55) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9012) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9012) ec26791_1024_1_55 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9012) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9012) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9012) ec26791_1024_1_55 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec26791_1024_1_55 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 9012) ec26791_1024_1_55

@[reducible] noncomputable def ec26791_1024_1_97 :
    Nat :=
  ec26791_1024_1_69 (nat_lit 1)

theorem ec26791_1024_1_98 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18044) ec26791_1024_1_52) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18044) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18044) ec26791_1024_1_52 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18044) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18044) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18044) ec26791_1024_1_52 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 18044) ec26791_1024_1_52

@[reducible] noncomputable def ec26791_1024_1_99 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18044) ec26791_1024_1_52 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18044) ec26791_1024_1_52

@[reducible] noncomputable def ec26791_1024_1_100 :
    Nat :=
  ec26791_1024_1_77 (nat_lit 1)

@[reducible] noncomputable def ec26791_1024_1_101 :
    Nat :=
  ec26791_1024_1_66 (nat_lit 1)

theorem ec26791_1024_1_102 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9012) ec26791_1024_1_55) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9012) ec26791_1024_1_55 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9012) ec26791_1024_1_55 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 9012) ec26791_1024_1_55 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9012) ec26791_1024_1_55 slots) k s → @LE.le.{0} Real Real.instLE x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 9012) ec26791_1024_1_55

@[reducible] noncomputable def ec26791_1024_1_103 :
    Nat :=
  ec26791_1024_1_64 (nat_lit 1)

@[reducible] noncomputable def ec26791_1024_1_104 :
    Nat :=
  ec26791_1024_1_75 (nat_lit 1)

@[reducible] noncomputable def ec26791_1024_1_105 :
    Nat :=
  ec26791_1024_1_76 (nat_lit 1)

theorem ec26791_1024_1_106 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9012) ec26791_1024_1_55), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9012) ec26791_1024_1_55 s ec26791_1024_1_55 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 9012) ec26791_1024_1_55

@[reducible] noncomputable def ec26791_1024_1_107 :
    Nat :=
  ec26791_1024_1_71 (nat_lit 1)

@[reducible] noncomputable def ec26791_1024_1_108 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec26791_1024_1_81

@[reducible] noncomputable def ec26791_1024_1_109 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec26791_1024_1_81

@[reducible] noncomputable def ec26791_1024_1_110 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec26791_1024_1_95

@[reducible] noncomputable def ec26791_1024_1_111 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec26791_1024_1_95

@[reducible] noncomputable def ec26791_1024_1_112 :
    Nat :=
  Nat.add (nat_lit 0) ec26791_1024_1_87

@[reducible] noncomputable def ec26791_1024_1_113 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18044) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18044) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18044) (nat_lit 1) ec26791_1024_1_38 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 18044))

@[reducible] noncomputable def ec26791_1024_1_114 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17512) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17512) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17512) (nat_lit 1) ec26791_1024_1_38 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 17512))

@[reducible] noncomputable def ec26791_1024_1_115 :
    Nat :=
  ec26791_1024_1_68 ec26791_1024_1_8

@[reducible] noncomputable def ec26791_1024_1_116 :
    Nat :=
  Nat.mul (nat_lit 4255) ec26791_1024_1_87

@[reducible] noncomputable def ec26791_1024_1_117 :
    Nat :=
  ec26791_1024_1_77 ec26791_1024_1_2

@[reducible] noncomputable def ec26791_1024_1_118 :
    Nat :=
  ec26791_1024_1_64 ec26791_1024_1_7

@[reducible] noncomputable def ec26791_1024_1_119 :
    Nat :=
  ec26791_1024_1_111 (nat_lit 1)

@[reducible] noncomputable def ec26791_1024_1_120 :
    Nat :=
  Nat.mul (nat_lit 595) ec26791_1024_1_79

@[reducible] noncomputable def ec26791_1024_1_121 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5776) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5776) (nat_lit 1) ec26791_1024_1_38 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5776))

@[reducible] noncomputable def ec26791_1024_1_122 :
    Nat :=
  Nat.mul (nat_lit 2125) ec26791_1024_1_97

@[reducible] noncomputable def ec26791_1024_1_123 :
    Nat :=
  ec26791_1024_1_108 (nat_lit 1)

@[reducible] noncomputable def ec26791_1024_1_124 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) (nat_lit 1) ec26791_1024_1_38 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004))

@[reducible] noncomputable def ec26791_1024_1_125 :
    Nat :=
  Nat.mul (nat_lit 297) ec26791_1024_1_100

@[reducible] noncomputable def ec26791_1024_1_126 :
    Nat :=
  ec26791_1024_1_61 ec26791_1024_1_2

@[reducible] noncomputable def ec26791_1024_1_127 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 11572) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11572) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 11572) (nat_lit 1) ec26791_1024_1_38 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 11572))

@[reducible] noncomputable def ec26791_1024_1_128 :
    Nat :=
  ec26791_1024_1_69 ec26791_1024_1_6

@[reducible] noncomputable def ec26791_1024_1_129 :
    Nat :=
  ec26791_1024_1_65 ec26791_1024_1_10

@[reducible] noncomputable def ec26791_1024_1_130 :
    Nat :=
  ec26791_1024_1_76 ec26791_1024_1_7

@[reducible] noncomputable def ec26791_1024_1_131 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 35064) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35064) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 35064) (nat_lit 1) ec26791_1024_1_38 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 35064))

@[reducible] noncomputable def ec26791_1024_1_132 :
    Nat :=
  Nat.mul (nat_lit 2125) ec26791_1024_1_88

@[reducible] noncomputable def ec26791_1024_1_133 :
    Nat :=
  ec26791_1024_1_72 ec26791_1024_1_10

@[reducible] noncomputable def ec26791_1024_1_134 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9012) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9012) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9012) (nat_lit 1) ec26791_1024_1_38 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 9012))

@[reducible] noncomputable def ec26791_1024_1_135 :
    Nat :=
  ec26791_1024_1_60 ec26791_1024_1_8

@[reducible] noncomputable def ec26791_1024_1_136 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 23164) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23164) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 23164) (nat_lit 1) ec26791_1024_1_38 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 23164))

@[reducible] noncomputable def ec26791_1024_1_137 :
    Nat :=
  ec26791_1024_1_110 (nat_lit 1)

@[reducible] noncomputable def ec26791_1024_1_138 :
    Nat :=
  ec26791_1024_1_71 ec26791_1024_1_1

@[reducible] noncomputable def ec26791_1024_1_139 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4515840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4515840) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4515840) (nat_lit 1) ec26791_1024_1_38 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4515840))

@[reducible] noncomputable def ec26791_1024_1_140 :
    Nat :=
  ec26791_1024_1_75 ec26791_1024_1_12

@[reducible] noncomputable def ec26791_1024_1_141 :
    Nat :=
  ec26791_1024_1_109 (nat_lit 1)

@[reducible] noncomputable def ec26791_1024_1_142 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5784) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5784) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5784) (nat_lit 1) ec26791_1024_1_38 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5784))

@[reducible] noncomputable def ec26791_1024_1_143 :
    Nat :=
  Nat.mul (nat_lit 4255) ec26791_1024_1_105

@[reducible] noncomputable def ec26791_1024_1_144 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec26791_1024_1_40 ec26791_1024_1_16

@[reducible] noncomputable def ec26791_1024_1_145 :
    Nat :=
  ec26791_1024_1_66 ec26791_1024_1_12

@[reducible] noncomputable def ec26791_1024_1_146 :
    Nat :=
  ec26791_1024_1_59 ec26791_1024_1_6

@[reducible] noncomputable def ec26791_1024_1_147 :
    Nat :=
  Nat.mul (nat_lit 4255) ec26791_1024_1_103

@[reducible] noncomputable def ec26791_1024_1_148 :
    Nat :=
  Nat.mul (nat_lit 2125) ec26791_1024_1_91

@[reducible] noncomputable def ec26791_1024_1_149 :
    Nat :=
  ec26791_1024_1_63 ec26791_1024_1_1

@[reducible] noncomputable def ec26791_1024_1_152 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 9999999999)) ec26791_1024_1_83

theorem ec26791_1024_1_153 :
    @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 10000000000) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 2) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 9765625) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.true (nat_lit 10000000000) (nat_lit 10) (nat_lit 2) (nat_lit 9765625) (@Eq.refl.{1} Bool Bool.true) (@Eq.refl.{1} Bool Bool.true)

@[reducible] noncomputable def ec26791_1024_1_155 :
    Nat :=
  ec26791_1024_1_59 ec26791_1024_1_24

@[reducible] noncomputable def ec26791_1024_1_156 :
    Nat :=
  Nat.mul (nat_lit 595) ec26791_1024_1_115

@[reducible] noncomputable def ec26791_1024_1_157 :
    Nat :=
  ec26791_1024_1_76 ec26791_1024_1_27

@[reducible] noncomputable def ec26791_1024_1_158 :
    Nat :=
  ec26791_1024_1_66 ec26791_1024_1_25

@[reducible] noncomputable def ec26791_1024_1_159 :
    Nat :=
  Nat.mul (nat_lit 128) ec26791_1024_1_118

@[reducible] noncomputable def ec26791_1024_1_160 :
    Nat :=
  ec26791_1024_1_63 ec26791_1024_1_28

@[reducible] noncomputable def ec26791_1024_1_161 :
    Nat :=
  ec26791_1024_1_77 ec26791_1024_1_19

@[reducible] noncomputable def ec26791_1024_1_162 :
    Nat :=
  ec26791_1024_1_111 ec26791_1024_1_11

@[reducible] noncomputable def ec26791_1024_1_163 :
    Nat :=
  Nat.mul (nat_lit 64) ec26791_1024_1_129

@[reducible] noncomputable def ec26791_1024_1_164 :
    Nat :=
  ec26791_1024_1_72 ec26791_1024_1_30

@[reducible] noncomputable def ec26791_1024_1_165 :
    Nat :=
  Nat.mul (nat_lit 1485) ec26791_1024_1_137

@[reducible] noncomputable def ec26791_1024_1_166 :
    Nat :=
  ec26791_1024_1_65 ec26791_1024_1_30

@[reducible] noncomputable def ec26791_1024_1_167 :
    Nat :=
  ec26791_1024_1_69 ec26791_1024_1_24

@[reducible] noncomputable def ec26791_1024_1_168 :
    Nat :=
  ec26791_1024_1_109 ec26791_1024_1_0

@[reducible] noncomputable def ec26791_1024_1_169 :
    Nat :=
  ec26791_1024_1_60 ec26791_1024_1_26

@[reducible] noncomputable def ec26791_1024_1_170 :
    Nat :=
  ec26791_1024_1_68 ec26791_1024_1_26

@[reducible] noncomputable def ec26791_1024_1_171 :
    Nat :=
  Nat.mul (nat_lit 2975) ec26791_1024_1_141

@[reducible] noncomputable def ec26791_1024_1_172 :
    Nat :=
  Nat.mul (nat_lit 594) ec26791_1024_1_140

@[reducible] noncomputable def ec26791_1024_1_173 :
    Nat :=
  ec26791_1024_1_75 ec26791_1024_1_25

@[reducible] noncomputable def ec26791_1024_1_174 :
    Nat :=
  ec26791_1024_1_108 ec26791_1024_1_0

@[reducible] noncomputable def ec26791_1024_1_175 :
    Nat :=
  ec26791_1024_1_61 ec26791_1024_1_19

@[reducible] noncomputable def ec26791_1024_1_176 :
    Nat :=
  ec26791_1024_1_110 ec26791_1024_1_11

@[reducible] noncomputable def ec26791_1024_1_177 :
    Nat :=
  Nat.mul (nat_lit 128) ec26791_1024_1_128

@[reducible] noncomputable def ec26791_1024_1_178 :
    Nat :=
  ec26791_1024_1_64 ec26791_1024_1_27

@[reducible] noncomputable def ec26791_1024_1_179 :
    Nat :=
  ec26791_1024_1_71 ec26791_1024_1_28

@[reducible] noncomputable def ec26791_1024_1_180 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 815679)) ec26791_1024_1_112

@[reducible] noncomputable def ec26791_1024_1_181 :
    Nat :=
  Nat.mul (nat_lit 256) ec26791_1024_1_158

@[reducible] noncomputable def ec26791_1024_1_182 :
    Nat :=
  Nat.mul (nat_lit 256) ec26791_1024_1_179

@[reducible] noncomputable def ec26791_1024_1_183 :
    Nat :=
  Nat.mul (nat_lit 256) ec26791_1024_1_169

@[reducible] noncomputable def ec26791_1024_1_184 :
    Nat :=
  ec26791_1024_1_109 ec26791_1024_1_29

@[reducible] noncomputable def ec26791_1024_1_185 :
    Nat :=
  Nat.mul (nat_lit 64) ec26791_1024_1_155

@[reducible] noncomputable def ec26791_1024_1_186 :
    Nat :=
  Nat.mul (nat_lit 10) ec26791_1024_1_160

@[reducible] noncomputable def ec26791_1024_1_187 :
    Nat :=
  Nat.mul (nat_lit 10) ec26791_1024_1_161

@[reducible] noncomputable def ec26791_1024_1_188 :
    Nat :=
  Nat.mul (nat_lit 128) ec26791_1024_1_175

@[reducible] noncomputable def ec26791_1024_1_189 :
    Nat :=
  ec26791_1024_1_111 ec26791_1024_1_31

@[reducible] noncomputable def ec26791_1024_1_190 :
    Nat :=
  ec26791_1024_1_108 ec26791_1024_1_29

@[reducible] noncomputable def ec26791_1024_1_191 :
    Nat :=
  Nat.mul (nat_lit 64) ec26791_1024_1_164

@[reducible] noncomputable def ec26791_1024_1_192 :
    Nat :=
  Nat.mul (nat_lit 4) ec26791_1024_1_167

@[reducible] noncomputable def ec26791_1024_1_193 :
    Nat :=
  Nat.mul (nat_lit 128) ec26791_1024_1_157

@[reducible] noncomputable def ec26791_1024_1_194 :
    Nat :=
  ec26791_1024_1_110 ec26791_1024_1_31

@[reducible] noncomputable def ec26791_1024_1_195 :
    Nat :=
  Nat.mul (nat_lit 10) ec26791_1024_1_194

@[reducible] noncomputable def ec26791_1024_1_196 :
    Nat :=
  ec26791_1024_1_109 ec26791_1024_1_47

@[reducible] noncomputable def ec26791_1024_1_197 :
    Nat :=
  ec26791_1024_1_110 ec26791_1024_1_54

@[reducible] noncomputable def ec26791_1024_1_198 :
    Nat :=
  ec26791_1024_1_108 ec26791_1024_1_47

@[reducible] noncomputable def ec26791_1024_1_199 :
    Nat :=
  Nat.mul (nat_lit 10) ec26791_1024_1_184

@[reducible] noncomputable def ec26791_1024_1_200 :
    Nat :=
  ec26791_1024_1_111 ec26791_1024_1_54

@[reducible] noncomputable def ec26791_1024_1_201 :
    Nat :=
  Nat.mul (nat_lit 128) ec26791_1024_1_198

@[reducible] noncomputable def ec26791_1024_1_202 :
    Nat :=
  Nat.mul (nat_lit 64) ec26791_1024_1_200

@[reducible] noncomputable def ec26791_1024_1_203 :
    Nat :=
  Nat.add ec26791_1024_1_82 ec26791_1024_1_90

@[reducible] noncomputable def ec26791_1024_1_206 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 35064) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35064) ec26791_1024_1_1) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 35064) ec26791_1024_1_1 ec26791_1024_1_16 ec26791_1024_1_131

@[reducible] noncomputable def ec26791_1024_1_207 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 23164) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23164) ec26791_1024_1_0) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 23164) ec26791_1024_1_0 ec26791_1024_1_17 ec26791_1024_1_136

@[reducible] noncomputable def ec26791_1024_1_208 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 11572) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11572) ec26791_1024_1_11) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 11572) ec26791_1024_1_11 ec26791_1024_1_17 ec26791_1024_1_127

@[reducible] noncomputable def ec26791_1024_1_211 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@OfNat.ofNat.{0} Real (nat_lit 2) (@instOfNatAtLeastTwo.{0} Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))

@[reducible] noncomputable def ec26791_1024_1_212 :
    Nat :=
  Nat.add ec26791_1024_1_135 ec26791_1024_1_94

@[reducible] noncomputable def ec26791_1024_1_214 :
    Nat :=
  Nat.add ec26791_1024_1_104 ec26791_1024_1_145

@[reducible] noncomputable def ec26791_1024_1_216 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 593)) ec26791_1024_1_214

@[reducible] noncomputable def ec26791_1024_1_217 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 594)) ec26791_1024_1_212

@[reducible] noncomputable def ec26791_1024_1_218 :
    Nat :=
  Nat.add ec26791_1024_1_177 ec26791_1024_1_116

@[reducible] noncomputable def ec26791_1024_1_219 :
    Nat :=
  Nat.add ec26791_1024_1_166 ec26791_1024_1_133

@[reducible] noncomputable def ec26791_1024_1_220 :
    Nat :=
  Nat.add ec26791_1024_1_130 ec26791_1024_1_178

@[reducible] noncomputable def ec26791_1024_1_221 :
    Nat :=
  Nat.add ec26791_1024_1_122 ec26791_1024_1_185

@[reducible] noncomputable def ec26791_1024_1_222 :
    Nat :=
  Nat.add ec26791_1024_1_187 ec26791_1024_1_126

@[reducible] noncomputable def ec26791_1024_1_223 :
    Nat :=
  Nat.add ec26791_1024_1_137 ec26791_1024_1_189

@[reducible] noncomputable def ec26791_1024_1_224 :
    Nat :=
  Nat.add ec26791_1024_1_138 ec26791_1024_1_186

@[reducible] noncomputable def ec26791_1024_1_225 :
    Nat :=
  Nat.add ec26791_1024_1_148 ec26791_1024_1_191

@[reducible] noncomputable def ec26791_1024_1_226 :
    Nat :=
  Nat.add ec26791_1024_1_193 ec26791_1024_1_147

@[reducible] noncomputable def ec26791_1024_1_227 :
    Nat :=
  Nat.add ec26791_1024_1_192 ec26791_1024_1_146

@[reducible] noncomputable def ec26791_1024_1_228 :
    Nat :=
  Nat.add ec26791_1024_1_125 ec26791_1024_1_188

@[reducible] noncomputable def ec26791_1024_1_229 :
    Nat :=
  Nat.add ec26791_1024_1_182 ec26791_1024_1_120

@[reducible] noncomputable def ec26791_1024_1_230 :
    Nat :=
  Nat.add ec26791_1024_1_190 ec26791_1024_1_141

@[reducible] noncomputable def ec26791_1024_1_231 :
    Nat :=
  ec26791_1024_1_9 ec26791_1024_1_219

@[reducible] noncomputable def ec26791_1024_1_232 :
    Nat :=
  ec26791_1024_1_3 ec26791_1024_1_220

@[reducible] noncomputable def ec26791_1024_1_233 :
    Nat :=
  ec26791_1024_1_9 ec26791_1024_1_218

@[reducible] noncomputable def ec26791_1024_1_234 :
    Nat :=
  Nat.add ec26791_1024_1_183 ec26791_1024_1_156

@[reducible] noncomputable def ec26791_1024_1_235 :
    Nat :=
  Nat.add ec26791_1024_1_172 ec26791_1024_1_181

@[reducible] noncomputable def ec26791_1024_1_237 :
    Nat :=
  ec26791_1024_1_5 ec26791_1024_1_228

@[reducible] noncomputable def ec26791_1024_1_238 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 8191)) ec26791_1024_1_227

@[reducible] noncomputable def ec26791_1024_1_239 :
    Nat :=
  ec26791_1024_1_5 ec26791_1024_1_229

@[reducible] noncomputable def ec26791_1024_1_240 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 639)) ec26791_1024_1_223

@[reducible] noncomputable def ec26791_1024_1_241 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 255)) ec26791_1024_1_224

@[reducible] noncomputable def ec26791_1024_1_242 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 511)) ec26791_1024_1_221

@[reducible] noncomputable def ec26791_1024_1_243 :
    Nat :=
  ec26791_1024_1_3 ec26791_1024_1_222

@[reducible] noncomputable def ec26791_1024_1_244 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 1279)) ec26791_1024_1_230

theorem ec26791_1024_1_249 :
    @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (nat_lit 0) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) ec26791_1024_1_211) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 1) ec26791_1024_1_38)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec26791_1024_1_211 ec26791_1024_1_38 Bool.false (nat_lit 1) (nat_lit 0) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.logTwo

@[reducible] noncomputable def ec26791_1024_1_250 :
    Nat :=
  Nat.add ec26791_1024_1_165 ec26791_1024_1_202

@[reducible] noncomputable def ec26791_1024_1_251 :
    Nat :=
  Nat.add ec26791_1024_1_201 ec26791_1024_1_171

@[reducible] noncomputable def ec26791_1024_1_252 :
    Nat :=
  Nat.add ec26791_1024_1_195 ec26791_1024_1_197

@[reducible] noncomputable def ec26791_1024_1_253 :
    Nat :=
  Nat.add ec26791_1024_1_199 ec26791_1024_1_196

@[reducible] noncomputable def ec26791_1024_1_259 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true ec26791_1024_1_254

@[reducible] noncomputable def ec26791_1024_1_262 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 128) ec26791_1024_1_259

@[reducible] noncomputable def ec26791_1024_1_271 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64) ec26791_1024_1_259

@[reducible] noncomputable def ec26791_1024_1_280 :
    Nat :=
  Nat.add ec26791_1024_1_180 ec26791_1024_1_238

@[reducible] noncomputable def ec26791_1024_1_284 :
    Nat :=
  Nat.add ec26791_1024_1_252 ec26791_1024_1_162

@[reducible] noncomputable def ec26791_1024_1_285 :
    Nat :=
  Nat.add ec26791_1024_1_174 ec26791_1024_1_253

@[reducible] noncomputable def ec26791_1024_1_286 :
    Nat :=
  ec26791_1024_1_3 ec26791_1024_1_285

@[reducible] noncomputable def ec26791_1024_1_288 :
    Nat :=
  ec26791_1024_1_9 ec26791_1024_1_284

@[reducible] noncomputable def ec26791_1024_1_305 :
    Nat :=
  Nat.add ec26791_1024_1_225 ec26791_1024_1_231

@[reducible] noncomputable def ec26791_1024_1_312 :
    Nat :=
  Nat.add ec26791_1024_1_226 ec26791_1024_1_232

@[reducible] noncomputable def ec26791_1024_1_339 :
    Nat :=
  Nat.add ec26791_1024_1_242 ec26791_1024_1_233

theorem ec26791_1024_1_344 :
    @LE.le.{0} Real Real.instLE ec26791_1024_1_211 ec26791_1024_1_38 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe ec26791_1024_1_211 ec26791_1024_1_38 ec26791_1024_1_249

theorem ec26791_1024_1_345 :
    @LE.le.{0} Real Real.instLE ec26791_1024_1_38 ec26791_1024_1_211 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe ec26791_1024_1_211 ec26791_1024_1_38 ec26791_1024_1_249

@[reducible] noncomputable def ec26791_1024_1_373 :
    Nat :=
  Nat.add ec26791_1024_1_251 ec26791_1024_1_286

@[reducible] noncomputable def ec26791_1024_1_374 :
    Nat :=
  Nat.add ec26791_1024_1_250 ec26791_1024_1_288

@[reducible] noncomputable def ec26791_1900_1_14 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 9765625) (nat_lit 1)

@[reducible] noncomputable def ec26791_1900_1_15 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 2) (nat_lit 1)

@[reducible] noncomputable def ec26791_1900_1_17 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 10000000000) (nat_lit 1)

@[reducible] noncomputable def ec26791_1900_1_18 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 5) (nat_lit 1)

@[reducible] noncomputable def ec26791_1900_1_35 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec26791_1900_1_18

@[reducible] noncomputable def ec26791_1900_1_36 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64) ec26791_1900_1_14

@[reducible] noncomputable def ec26791_1900_1_37 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 128) ec26791_1900_1_18

@[reducible] noncomputable def ec26791_1900_1_40 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec26791_1900_1_18

@[reducible] noncomputable def ec26791_1900_1_41 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 128) ec26791_1900_1_17

@[reducible] noncomputable def ec26791_1900_1_43 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec26791_1900_1_15

@[reducible] noncomputable def ec26791_1900_1_45 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64) ec26791_1900_1_17

@[reducible] noncomputable def ec26791_1900_1_46 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 128) ec26791_1900_1_14

@[reducible] noncomputable def ec26791_1900_1_67 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 297) ec26791_1900_1_38

@[reducible] noncomputable def ec26791_1900_1_69 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1485) ec26791_1900_1_38

@[reducible] noncomputable def ec26791_1900_1_70 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 53125) ec26791_1900_1_38

@[reducible] noncomputable def ec26791_1900_1_71 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2975) ec26791_1900_1_38

@[reducible] noncomputable def ec26791_1900_1_73 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4255) ec26791_1900_1_38

@[reducible] noncomputable def ec26791_1900_1_79 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2125) ec26791_1900_1_38

@[reducible] noncomputable def ec26791_1900_1_81 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 595) ec26791_1900_1_38

@[reducible] noncomputable def ec26791_1900_1_139 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec26791_1900_1_43 ec26791_1900_1_14

theorem ec26791_1900_1_164 :
    @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 10000000000) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 2) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 9765625) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.true (nat_lit 10000000000) (nat_lit 10) (nat_lit 2) (nat_lit 9765625) (@Eq.refl.{1} Bool Bool.true) (@Eq.refl.{1} Bool Bool.true)

@[reducible] noncomputable def ec26791_1900_1_229 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@OfNat.ofNat.{0} Real (nat_lit 2) (@instOfNatAtLeastTwo.{0} Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))

theorem ec26791_1900_1_272 :
    @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (nat_lit 0) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) ec26791_1900_1_229) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 1) ec26791_1900_1_38)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec26791_1900_1_229 ec26791_1900_1_38 Bool.false (nat_lit 1) (nat_lit 0) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.logTwo

@[reducible] noncomputable def ec26791_1900_1_282 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true ec26791_1900_1_277

@[reducible] noncomputable def ec26791_1900_1_289 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 128) ec26791_1900_1_282

@[reducible] noncomputable def ec26791_1900_1_290 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64) ec26791_1900_1_282

theorem ec26791_1900_1_376 :
    @LE.le.{0} Real Real.instLE ec26791_1900_1_38 ec26791_1900_1_229 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe ec26791_1900_1_229 ec26791_1900_1_38 ec26791_1900_1_272

theorem ec26791_1900_1_377 :
    @LE.le.{0} Real Real.instLE ec26791_1900_1_229 ec26791_1900_1_38 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe ec26791_1900_1_229 ec26791_1900_1_38 ec26791_1900_1_272

@[reducible] noncomputable def ec26791_1964_1_21 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000000000) ec26791_1964_1_17

@[reducible] noncomputable def ec26791_1964_1_22 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec26791_1964_1_17

@[reducible] noncomputable def ec26791_2035_1_14 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 9765625) (nat_lit 1)

@[reducible] noncomputable def ec26791_2035_1_15 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 2) (nat_lit 1)

@[reducible] noncomputable def ec26791_2035_1_17 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 5) (nat_lit 1)

@[reducible] noncomputable def ec26791_2035_1_19 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 10000000000) (nat_lit 1)

@[reducible] noncomputable def ec26791_2035_1_34 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 128) ec26791_2035_1_19

@[reducible] noncomputable def ec26791_2035_1_36 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64) ec26791_2035_1_14

@[reducible] noncomputable def ec26791_2035_1_37 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec26791_2035_1_17

@[reducible] noncomputable def ec26791_2035_1_38 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64) ec26791_2035_1_19

@[reducible] noncomputable def ec26791_2035_1_42 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 128) ec26791_2035_1_17

@[reducible] noncomputable def ec26791_2035_1_43 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec26791_2035_1_15

@[reducible] noncomputable def ec26791_2035_1_45 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec26791_2035_1_17

@[reducible] noncomputable def ec26791_2035_1_46 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 128) ec26791_2035_1_14

@[reducible] noncomputable def ec26791_2035_1_64 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2125) ec26791_2035_1_40

@[reducible] noncomputable def ec26791_2035_1_65 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4255) ec26791_2035_1_40

@[reducible] noncomputable def ec26791_2035_1_68 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1485) ec26791_2035_1_40

@[reducible] noncomputable def ec26791_2035_1_69 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2975) ec26791_2035_1_40

@[reducible] noncomputable def ec26791_2035_1_75 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 297) ec26791_2035_1_40

@[reducible] noncomputable def ec26791_2035_1_80 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 53125) ec26791_2035_1_40

@[reducible] noncomputable def ec26791_2035_1_81 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 595) ec26791_2035_1_40

@[reducible] noncomputable def ec26791_2035_1_154 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec26791_2035_1_43 ec26791_2035_1_14

theorem ec26791_2035_1_165 :
    @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 10000000000) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 2) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 9765625) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.true (nat_lit 10000000000) (nat_lit 10) (nat_lit 2) (nat_lit 9765625) (@Eq.refl.{1} Bool Bool.true) (@Eq.refl.{1} Bool Bool.true)

@[reducible] noncomputable def ec26791_2035_1_228 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@OfNat.ofNat.{0} Real (nat_lit 2) (@instOfNatAtLeastTwo.{0} Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))

theorem ec26791_2035_1_272 :
    @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (nat_lit 0) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) ec26791_2035_1_228) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 1) ec26791_2035_1_40)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec26791_2035_1_228 ec26791_2035_1_40 Bool.false (nat_lit 1) (nat_lit 0) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.logTwo

@[reducible] noncomputable def ec26791_2035_1_282 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true ec26791_2035_1_277

@[reducible] noncomputable def ec26791_2035_1_291 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64) ec26791_2035_1_282

@[reducible] noncomputable def ec26791_2035_1_294 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 128) ec26791_2035_1_282

theorem ec26791_2035_1_376 :
    @LE.le.{0} Real Real.instLE ec26791_2035_1_40 ec26791_2035_1_228 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe ec26791_2035_1_228 ec26791_2035_1_40 ec26791_2035_1_272

theorem ec26791_2035_1_377 :
    @LE.le.{0} Real Real.instLE ec26791_2035_1_228 ec26791_2035_1_40 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe ec26791_2035_1_228 ec26791_2035_1_40 ec26791_2035_1_272

@[reducible] noncomputable def ec26791_2104_1_18 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000000000) ec26791_2104_1_13

@[reducible] noncomputable def ec26791_2104_1_19 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec26791_2104_1_13

@[reducible] noncomputable def ec26791_2342_1_12 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec26791_2342_1_10

@[reducible] noncomputable def ec26791_2686_1_14 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 9765625) (nat_lit 1)

@[reducible] noncomputable def ec26791_2686_1_15 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 10000000000) (nat_lit 1)

@[reducible] noncomputable def ec26791_2686_1_17 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 2) (nat_lit 1)

@[reducible] noncomputable def ec26791_2686_1_19 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 5) (nat_lit 1)

@[reducible] noncomputable def ec26791_2686_1_36 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec26791_2686_1_19

@[reducible] noncomputable def ec26791_2686_1_37 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 128) ec26791_2686_1_19

@[reducible] noncomputable def ec26791_2686_1_38 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec26791_2686_1_19

@[reducible] noncomputable def ec26791_2686_1_39 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 128) ec26791_2686_1_15

@[reducible] noncomputable def ec26791_2686_1_41 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64) ec26791_2686_1_14

@[reducible] noncomputable def ec26791_2686_1_43 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec26791_2686_1_17

@[reducible] noncomputable def ec26791_2686_1_46 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64) ec26791_2686_1_15

@[reducible] noncomputable def ec26791_2686_1_47 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 128) ec26791_2686_1_14

@[reducible] noncomputable def ec26791_2686_1_65 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 297) ec26791_2686_1_42

@[reducible] noncomputable def ec26791_2686_1_70 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 53125) ec26791_2686_1_42

@[reducible] noncomputable def ec26791_2686_1_71 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1485) ec26791_2686_1_42

@[reducible] noncomputable def ec26791_2686_1_73 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2975) ec26791_2686_1_42

@[reducible] noncomputable def ec26791_2686_1_80 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2125) ec26791_2686_1_42

@[reducible] noncomputable def ec26791_2686_1_82 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 595) ec26791_2686_1_42

@[reducible] noncomputable def ec26791_2686_1_84 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4255) ec26791_2686_1_42

@[reducible] noncomputable def ec26791_2686_1_127 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec26791_2686_1_43 ec26791_2686_1_14

theorem ec26791_2686_1_167 :
    @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 10000000000) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 2) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 9765625) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.true (nat_lit 10000000000) (nat_lit 10) (nat_lit 2) (nat_lit 9765625) (@Eq.refl.{1} Bool Bool.true) (@Eq.refl.{1} Bool Bool.true)

@[reducible] noncomputable def ec26791_2686_1_229 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@OfNat.ofNat.{0} Real (nat_lit 2) (@instOfNatAtLeastTwo.{0} Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))

theorem ec26791_2686_1_271 :
    @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (nat_lit 0) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) ec26791_2686_1_229) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 1) ec26791_2686_1_42)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec26791_2686_1_229 ec26791_2686_1_42 Bool.false (nat_lit 1) (nat_lit 0) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.logTwo

@[reducible] noncomputable def ec26791_2686_1_281 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true ec26791_2686_1_276

@[reducible] noncomputable def ec26791_2686_1_283 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 128) ec26791_2686_1_281

@[reducible] noncomputable def ec26791_2686_1_288 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64) ec26791_2686_1_281

theorem ec26791_2686_1_376 :
    @LE.le.{0} Real Real.instLE ec26791_2686_1_229 ec26791_2686_1_42 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe ec26791_2686_1_229 ec26791_2686_1_42 ec26791_2686_1_271

theorem ec26791_2686_1_377 :
    @LE.le.{0} Real Real.instLE ec26791_2686_1_42 ec26791_2686_1_229 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe ec26791_2686_1_229 ec26791_2686_1_42 ec26791_2686_1_271

@[reducible] noncomputable def ec26791_2786_1_23 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 9765625) (nat_lit 1)

@[reducible] noncomputable def ec26791_2786_1_24 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 2) (nat_lit 1)

@[reducible] noncomputable def ec26791_2786_1_27 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 5) (nat_lit 1)

@[reducible] noncomputable def ec26791_2786_1_28 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (nat_lit 1)

@[reducible] noncomputable def ec26791_2786_1_30 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (nat_lit 1)

@[reducible] noncomputable def ec26791_2786_1_34 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 10000000000) (nat_lit 1)

@[reducible] noncomputable def ec26791_2786_1_35 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 100000) (nat_lit 1)

@[reducible] noncomputable def ec26791_2786_1_36 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 3125) (nat_lit 1)

@[reducible] noncomputable def ec26791_2786_1_51 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 5) ec26791_2786_1_28

@[reducible] noncomputable def ec26791_2786_1_59 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec26791_2786_1_24

@[reducible] noncomputable def ec26791_2786_1_72 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18446744073709551616) ec26791_2786_1_55

@[reducible] noncomputable def ec26791_2786_1_74 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec26791_2786_1_55

@[reducible] noncomputable def ec26791_2786_1_75 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec26791_2786_1_55

@[reducible] noncomputable def ec26791_2786_1_76 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 7) ec26791_2786_1_55

@[reducible] noncomputable def ec26791_2786_1_77 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec26791_2786_1_55

@[reducible] noncomputable def ec26791_2786_1_78 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000000000) ec26791_2786_1_55

theorem ec26791_2786_1_87 :
    ∀ (b c : Real), @LE.le.{0} Real Real.instLE ec26791_2786_1_78 b → @LE.le.{0} Real Real.instLE b c → @LE.le.{0} Real Real.instLE ec26791_2786_1_78 c :=
  OAI.NumberTheory.Transcendence.Arith.Scl.chainWW ec26791_2786_1_78

@[reducible] noncomputable def ec26791_2786_1_142 :
    Real :=
  @OfNat.ofNat.{0} Real (nat_lit 2) (@instOfNatAtLeastTwo.{0} Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))

@[reducible] noncomputable def ec26791_2786_1_149 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec26791_2786_1_142

@[reducible] noncomputable def ec26791_2786_1_155 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true ec26791_2786_1_142

@[reducible] noncomputable def ec26791_2786_1_157 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec26791_2786_1_149

@[reducible] noncomputable def ec26791_2786_1_159 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec26791_2786_1_149

@[reducible] noncomputable def ec26791_2786_1_161 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64) ec26791_2786_1_149

@[reducible] noncomputable def ec26791_2786_1_174 :
    Real → Real :=
  ec26791_2786_1_65 ec26791_2786_1_149

@[reducible] noncomputable def ec26791_2786_1_190 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec26791_2786_1_77 ec26791_2786_1_161

@[reducible] noncomputable def ec26791_2786_1_214 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true ec26791_2786_1_205

@[reducible] noncomputable def ec26791_3356_1_5 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 10000000000) (nat_lit 1)

@[reducible] noncomputable def ec26791_3356_1_6 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 9765625) (nat_lit 1)

@[reducible] noncomputable def ec26791_3356_1_8 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 5) (nat_lit 1)

@[reducible] noncomputable def ec26791_3356_1_10 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 2) (nat_lit 1)

@[reducible] noncomputable def ec26791_3356_1_11 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 4) (nat_lit 1)

@[reducible] noncomputable def ec26791_3356_1_20 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec26791_3356_1_10

@[reducible] noncomputable def ec26791_3356_1_50 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@OfNat.ofNat.{0} Real (nat_lit 2) (@instOfNatAtLeastTwo.{0} Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))

theorem ec26791_3356_1_77 :
    ∀ (c : Real), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec26791_3356_1_73 → @LE.le.{0} Real Real.instLE ec26791_3356_1_73 c → @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero c :=
  OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec26791_3356_1_73

@[reducible] noncomputable def ec26791_3356_1_78 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true ec26791_3356_1_73

@[reducible] noncomputable def ec26791_4046_1_5 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 5) (nat_lit 1)

@[reducible] noncomputable def ec26791_4046_1_6 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 10000000000) (nat_lit 1)

@[reducible] noncomputable def ec26791_4046_1_7 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 9765625) (nat_lit 1)

@[reducible] noncomputable def ec26791_4046_1_10 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 2) (nat_lit 1)

@[reducible] noncomputable def ec26791_4046_1_40 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@OfNat.ofNat.{0} Real (nat_lit 2) (@instOfNatAtLeastTwo.{0} Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))

@[reducible] noncomputable def ec26791_4046_1_67 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true ec26791_4046_1_63

@[reducible] noncomputable def ec26791_4107_1_5 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 10000000000) (nat_lit 1)

@[reducible] noncomputable def ec26791_4107_1_6 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 2) (nat_lit 1)

@[reducible] noncomputable def ec26791_4107_1_7 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 9765625) (nat_lit 1)

@[reducible] noncomputable def ec26791_4107_1_9 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 5) (nat_lit 1)

@[reducible] noncomputable def ec26791_4107_1_15 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec26791_4107_1_6

@[reducible] noncomputable def ec26791_4107_1_39 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@OfNat.ofNat.{0} Real (nat_lit 2) (@instOfNatAtLeastTwo.{0} Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))

@[reducible] noncomputable def ec26791_4107_1_67 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true ec26791_4107_1_63

@[reducible] noncomputable def ec26791_4174_1_5 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 2) (nat_lit 1)

@[reducible] noncomputable def ec26791_4174_1_6 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 10000000000) (nat_lit 1)

@[reducible] noncomputable def ec26791_4174_1_7 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 9765625) (nat_lit 1)

@[reducible] noncomputable def ec26791_4174_1_8 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 5) (nat_lit 1)

@[reducible] noncomputable def ec26791_4174_1_16 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec26791_4174_1_5

@[reducible] noncomputable def ec26791_4174_1_40 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@OfNat.ofNat.{0} Real (nat_lit 2) (@instOfNatAtLeastTwo.{0} Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))

@[reducible] noncomputable def ec26791_4174_1_67 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true ec26791_4174_1_63

@[reducible] noncomputable def ec26791_4298_1_8 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec26791_4298_1_6

end OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement
end
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_SimulationPrimes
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

@[reducible] noncomputable def ec99356_656_1_1 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 676) (nat_lit 1)

@[reducible] noncomputable def ec99356_656_1_2 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)

@[reducible] noncomputable def ec99356_656_1_4 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 233644) (nat_lit 1)

@[reducible] noncomputable def ec99356_656_1_9 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (nat_lit 1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (nat_lit 1)

@[reducible] noncomputable def ec99356_656_1_10 :
    Real → Real :=
  fun (A : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp A)

@[reducible] noncomputable def ec99356_656_1_12 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 676) ec99356_656_1_1

@[reducible] noncomputable def ec99356_656_1_13 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec99356_656_1_2 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec99356_656_1_2) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) ec99356_656_1_2

@[reducible] noncomputable def ec99356_656_1_15 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 233644) ec99356_656_1_4

@[reducible] noncomputable def ec99356_656_1_17 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec99356_656_1_2

@[reducible] noncomputable def ec99356_656_1_30 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec99356_656_1_17 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec99356_656_1_17

@[reducible] noncomputable def ec99356_656_1_31 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 233644) ec99356_656_1_15

@[reducible] noncomputable def ec99356_656_1_32 :
    Int → Real :=
  fun (e : Int) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99356_656_1_16 e)

@[reducible] noncomputable def ec99356_656_1_53 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 233644) ec99356_656_1_31

@[reducible] noncomputable def ec99356_656_1_55 :
    Int → Real :=
  fun (e : Int) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99356_656_1_41 e)

@[reducible] noncomputable def ec99356_656_1_56 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec99356_656_1_39

@[reducible] noncomputable def ec99356_656_1_57 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  ec99356_656_1_9 ec99356_656_1_21 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

@[reducible] noncomputable def ec99356_656_1_60 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 676) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 676) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 676) (nat_lit 1) ec99356_656_1_21 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 676))

@[reducible] noncomputable def ec99356_656_1_63 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 233644) ec99356_656_1_53

@[reducible] noncomputable def ec99356_656_1_66 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 233644) ec99356_656_1_63

@[reducible] noncomputable def ec99356_656_1_68 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 233644) ec99356_656_1_66

@[reducible] noncomputable def ec99356_656_1_73 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 233644) ec99356_656_1_68

@[reducible] noncomputable def ec99356_656_1_75 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 233644) ec99356_656_1_73

@[reducible] noncomputable def ec99356_656_1_79 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 233644) ec99356_656_1_75

@[reducible] noncomputable def ec99356_656_1_81 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec99356_656_1_77

@[reducible] noncomputable def ec99356_656_1_85 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 233644) ec99356_656_1_79

@[reducible] noncomputable def ec99356_656_1_92 :
    Int → Real :=
  fun (e : Int) ↦ ec99356_656_1_69 e ec99356_656_1_56

@[reducible] noncomputable def ec99356_656_1_94 :
    Int → Real :=
  fun (e : Int) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99356_656_1_90 e)

@[reducible] noncomputable def ec99356_656_1_102 :
    Int → Real :=
  fun (e : Int) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99356_656_1_96 e)

@[reducible] noncomputable def ec99356_656_1_109 :
    Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 233644) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 233644) (nat_lit 1)) :=
  fun (e : Int) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 233644) (nat_lit 1) (ec99356_656_1_94 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 233644))

@[reducible] noncomputable def ec99356_656_1_111 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  fun (A : Real) ↦ ec99356_656_1_9 (ec99356_656_1_99 A) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

@[reducible] noncomputable def ec99356_656_1_117 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec99356_656_1_2) :=
  ec99356_656_1_13 ec99356_656_1_77 ec99356_656_1_57

@[reducible] noncomputable def ec99356_656_1_119 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 676) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 676) ec99356_656_1_1) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 676) ec99356_656_1_1 ec99356_656_1_81 ec99356_656_1_60

@[reducible] noncomputable def ec99356_656_1_122 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec99356_656_1_2) :=
  fun (A : Real) ↦ ec99356_656_1_13 A (ec99356_656_1_111 A)

@[reducible] noncomputable def ec99356_656_1_129 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  ec99356_656_1_30 ec99356_656_1_117

@[reducible] noncomputable def ec99356_656_1_133 :
    Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 233644) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 233644) ec99356_656_1_4) :=
  fun (e : Int) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 233644) ec99356_656_1_4 ec99356_656_1_21 (ec99356_656_1_109 e)

@[reducible] noncomputable def ec99356_656_1_136 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 676) ec99356_656_1_12 ec99356_656_1_119

@[reducible] noncomputable def ec99356_656_1_141 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (A : Real) ↦ ec99356_656_1_30 (ec99356_656_1_122 A)

@[reducible] noncomputable def ec99356_656_1_160 :
    Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 233644) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 233644) ec99356_656_1_15) :=
  fun (e : Int) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 233644) ec99356_656_1_15 (ec99356_656_1_92 e) (ec99356_656_1_133 e)

@[reducible] noncomputable def ec99356_656_1_173 :
    Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 233644) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 233644) ec99356_656_1_31) :=
  fun (e : Int) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 233644) ec99356_656_1_31 ec99356_656_1_81 (ec99356_656_1_160 e)

@[reducible] noncomputable def ec99356_656_1_178 :
    Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 233644) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 233644) ec99356_656_1_53) :=
  fun (e : Int) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 233644) ec99356_656_1_53 (ec99356_656_1_102 e) (ec99356_656_1_173 e)

@[reducible] noncomputable def ec99356_656_1_182 :
    Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 233644) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 233644) ec99356_656_1_63) :=
  fun (e : Int) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 233644) ec99356_656_1_63 (ec99356_656_1_32 e) (ec99356_656_1_178 e)

@[reducible] noncomputable def ec99356_656_1_184 :
    Int → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 233644) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 233644) ec99356_656_1_66) :=
  fun (e : Int) (A : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 233644) ec99356_656_1_66 (ec99356_656_1_99 A) (ec99356_656_1_182 e)

@[reducible] noncomputable def ec99356_656_1_187 :
    Int → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 233644) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 233644) ec99356_656_1_68) :=
  fun (e : Int) (A : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 233644) ec99356_656_1_68 (ec99356_656_1_38 e) (ec99356_656_1_184 e A)

@[reducible] noncomputable def ec99356_656_1_190 :
    Int → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 233644) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 233644) ec99356_656_1_73) :=
  fun (e : Int) (A : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 233644) ec99356_656_1_73 (ec99356_656_1_55 e) (ec99356_656_1_187 e A)

@[reducible] noncomputable def ec99356_656_1_191 :
    Int → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 233644) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 233644) ec99356_656_1_75) :=
  fun (e : Int) (A : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 233644) ec99356_656_1_75 (ec99356_656_1_10 A) (ec99356_656_1_190 e A)

@[reducible] noncomputable def ec99356_656_1_192 :
    Int → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 233644) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 233644) ec99356_656_1_79) :=
  fun (e : Int) (A : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 233644) ec99356_656_1_79 A (ec99356_656_1_191 e A)

@[reducible] noncomputable def ec99356_656_1_194 :
    Int → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (e : Int) (A : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 233644) ec99356_656_1_85 (ec99356_656_1_192 e A)

@[reducible] noncomputable def ec99356_656_1_242 :
    Int → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 233644) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 233644) ec99356_656_1_66) :=
  fun (e : Int) (A : Real) ↦ ec99356_656_1_184 e A

@[reducible] noncomputable def ec99356_1262_1_2 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 268) (nat_lit 1)

@[reducible] noncomputable def ec99356_1262_1_6 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 88616) (nat_lit 1)

@[reducible] noncomputable def ec99356_1262_1_7 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 50700) (nat_lit 1)

@[reducible] noncomputable def ec99356_1262_1_10 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (nat_lit 1)

@[reducible] noncomputable def ec99356_1262_1_11 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22000) (nat_lit 1)

@[reducible] noncomputable def ec99356_1262_1_12 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 34068) (nat_lit 1)

@[reducible] noncomputable def ec99356_1262_1_13 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 256) (nat_lit 1)

@[reducible] noncomputable def ec99356_1262_1_22 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 61440) (nat_lit 1)

@[reducible] noncomputable def ec99356_1262_1_23 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5505028) (nat_lit 1)

@[reducible] noncomputable def ec99356_1262_1_24 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1048576) (nat_lit 1)

@[reducible] noncomputable def ec99356_1262_1_26 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 108) (nat_lit 1)

@[reducible] noncomputable def ec99356_1262_1_31 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1048584) (nat_lit 1)

@[reducible] noncomputable def ec99356_1262_1_32 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12808) (nat_lit 1)

@[reducible] noncomputable def ec99356_1262_1_33 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) (nat_lit 1)

@[reducible] noncomputable def ec99356_1262_1_38 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (nat_lit 1)

@[reducible] noncomputable def ec99356_1262_1_41 :
    Real → Real :=
  fun (L : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp L)

@[reducible] noncomputable def ec99356_1262_1_42 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (nat_lit 1)

@[reducible] noncomputable def ec99356_1262_1_43 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 25) (nat_lit 1)

@[reducible] noncomputable def ec99356_1262_1_46 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 100) (nat_lit 1)

@[reducible] noncomputable def ec99356_1262_1_47 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 268) ec99356_1262_1_2

@[reducible] noncomputable def ec99356_1262_1_48 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 34068) ec99356_1262_1_12

@[reducible] noncomputable def ec99356_1262_1_50 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1048576) ec99356_1262_1_24

@[reducible] noncomputable def ec99356_1262_1_51 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 108) ec99356_1262_1_26

@[reducible] noncomputable def ec99356_1262_1_52 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12808) ec99356_1262_1_32

@[reducible] noncomputable def ec99356_1262_1_53 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1048584) ec99356_1262_1_31

@[reducible] noncomputable def ec99356_1262_1_54 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 88616) ec99356_1262_1_6

@[reducible] noncomputable def ec99356_1262_1_55 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 61440) ec99356_1262_1_22

@[reducible] noncomputable def ec99356_1262_1_57 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22000) ec99356_1262_1_11

@[reducible] noncomputable def ec99356_1262_1_58 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 50700) ec99356_1262_1_7

@[reducible] noncomputable def ec99356_1262_1_60 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec99356_1262_1_10

@[reducible] noncomputable def ec99356_1262_1_63 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5505028) ec99356_1262_1_23

@[reducible] noncomputable def ec99356_1262_1_64 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) ec99356_1262_1_33

@[reducible] noncomputable def ec99356_1262_1_66 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 256) ec99356_1262_1_13

@[reducible] noncomputable def ec99356_1262_1_82 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5505028) ec99356_1262_1_63

@[reducible] noncomputable def ec99356_1262_1_84 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 108) ec99356_1262_1_51

@[reducible] noncomputable def ec99356_1262_1_85 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1048584) ec99356_1262_1_53

@[reducible] noncomputable def ec99356_1262_1_86 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 34068) ec99356_1262_1_48

@[reducible] noncomputable def ec99356_1262_1_87 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 50700) ec99356_1262_1_58

@[reducible] noncomputable def ec99356_1262_1_88 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 268) ec99356_1262_1_47

@[reducible] noncomputable def ec99356_1262_1_89 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 256) ec99356_1262_1_66

@[reducible] noncomputable def ec99356_1262_1_90 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 88616) ec99356_1262_1_54

@[reducible] noncomputable def ec99356_1262_1_92 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec99356_1262_1_60

@[reducible] noncomputable def ec99356_1262_1_93 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12808) ec99356_1262_1_52

@[reducible] noncomputable def ec99356_1262_1_95 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 61440) ec99356_1262_1_55

@[reducible] noncomputable def ec99356_1262_1_98 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22000) ec99356_1262_1_57

@[reducible] noncomputable def ec99356_1262_1_102 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99356_1262_1_86

@[reducible] noncomputable def ec99356_1262_1_120 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 5957) ec99356_1262_1_78

@[reducible] noncomputable def ec99356_1262_1_121 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99356_1262_1_95

@[reducible] noncomputable def ec99356_1262_1_124 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec99356_1262_1_78

@[reducible] noncomputable def ec99356_1262_1_129 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99356_1262_1_95

@[reducible] noncomputable def ec99356_1262_1_130 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99356_1262_1_86

@[reducible] noncomputable def ec99356_1262_1_136 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 22000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22000) (nat_lit 1)) :=
  fun (L : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 22000) (nat_lit 1) (ec99356_1262_1_41 L) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 22000))

@[reducible] noncomputable def ec99356_1262_1_138 :
    Nat :=
  ec99356_1262_1_121 (nat_lit 1)

@[reducible] noncomputable def ec99356_1262_1_147 :
    Nat :=
  ec99356_1262_1_130 (nat_lit 1)

@[reducible] noncomputable def ec99356_1262_1_148 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22000) ec99356_1262_1_98

@[reducible] noncomputable def ec99356_1262_1_151 :
    Nat :=
  ec99356_1262_1_129 (nat_lit 1)

theorem ec99356_1262_1_153 :
    ∀ (b c : Real), @LE.le.{0} Real Real.instLE ec99356_1262_1_124 b → @LE.le.{0} Real Real.instLE b c → @LE.le.{0} Real Real.instLE ec99356_1262_1_124 c :=
  OAI.NumberTheory.Transcendence.Arith.Scl.chainWW ec99356_1262_1_124

@[reducible] noncomputable def ec99356_1262_1_160 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 88616) ec99356_1262_1_90

@[reducible] noncomputable def ec99356_1262_1_162 :
    Nat :=
  ec99356_1262_1_102 (nat_lit 1)

@[reducible] noncomputable def ec99356_1262_1_167 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec99356_1262_1_122

@[reducible] noncomputable def ec99356_1262_1_170 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99356_1262_1_160

@[reducible] noncomputable def ec99356_1262_1_172 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 268) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 268) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 268) (nat_lit 1) ec99356_1262_1_78 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 268))

@[reducible] noncomputable def ec99356_1262_1_176 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) (nat_lit 1) ec99356_1262_1_78 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16))

@[reducible] noncomputable def ec99356_1262_1_178 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 50700) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 50700) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 50700) (nat_lit 1) ec99356_1262_1_78 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 50700))

@[reducible] noncomputable def ec99356_1262_1_183 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 34068) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 34068) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 34068) (nat_lit 1) ec99356_1262_1_78 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 34068))

@[reducible] noncomputable def ec99356_1262_1_187 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5505028) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5505028) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5505028) (nat_lit 1) ec99356_1262_1_78 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5505028))

@[reducible] noncomputable def ec99356_1262_1_188 :
    Nat :=
  ec99356_1262_1_130 ec99356_1262_1_12

@[reducible] noncomputable def ec99356_1262_1_189 :
    Nat :=
  ec99356_1262_1_170 (nat_lit 1)

@[reducible] noncomputable def ec99356_1262_1_190 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) (nat_lit 1) ec99356_1262_1_78 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680))

@[reducible] noncomputable def ec99356_1262_1_191 :
    Nat :=
  Nat.mul (nat_lit 5957) ec99356_1262_1_138

@[reducible] noncomputable def ec99356_1262_1_198 :
    Nat :=
  Nat.mul (nat_lit 10) ec99356_1262_1_151

@[reducible] noncomputable def ec99356_1262_1_203 :
    Nat :=
  ec99356_1262_1_102 ec99356_1262_1_12

@[reducible] noncomputable def ec99356_1262_1_204 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12808) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12808) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12808) (nat_lit 1) ec99356_1262_1_78 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12808))

@[reducible] noncomputable def ec99356_1262_1_206 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1048576) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1048576) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1048576) (nat_lit 1) ec99356_1262_1_78 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1048576))

@[reducible] noncomputable def ec99356_1262_1_208 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1048584) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1048584) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1048584) (nat_lit 1) ec99356_1262_1_78 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1048584))

@[reducible] noncomputable def ec99356_1262_1_211 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 256) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 256) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 256) (nat_lit 1) ec99356_1262_1_78 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 256))

@[reducible] noncomputable def ec99356_1262_1_212 :
    Nat :=
  Nat.mul (nat_lit 5957) ec99356_1262_1_147

@[reducible] noncomputable def ec99356_1262_1_215 :
    Nat :=
  ec99356_1262_1_121 ec99356_1262_1_22

@[reducible] noncomputable def ec99356_1262_1_216 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 61440) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 61440) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 61440) (nat_lit 1) ec99356_1262_1_78 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 61440))

@[reducible] noncomputable def ec99356_1262_1_218 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 108) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 108) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 108) (nat_lit 1) ec99356_1262_1_78 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 108))

@[reducible] noncomputable def ec99356_1262_1_219 :
    Nat :=
  ec99356_1262_1_129 ec99356_1262_1_22

@[reducible] noncomputable def ec99356_1262_1_220 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22000) ec99356_1262_1_148

@[reducible] noncomputable def ec99356_1262_1_221 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 88616) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 88616) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 88616) (nat_lit 1) ec99356_1262_1_78 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 88616))

@[reducible] noncomputable def ec99356_1262_1_222 :
    Nat :=
  Nat.add (nat_lit 0) ec99356_1262_1_138

@[reducible] noncomputable def ec99356_1262_1_224 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1280) ec99356_1262_1_167

@[reducible] noncomputable def ec99356_1262_1_226 :
    Nat :=
  ec99356_1262_1_130 ec99356_1262_1_48

@[reducible] noncomputable def ec99356_1262_1_230 :
    Nat :=
  ec99356_1262_1_102 ec99356_1262_1_48

@[reducible] noncomputable def ec99356_1262_1_236 :
    Nat :=
  ec99356_1262_1_121 ec99356_1262_1_55

@[reducible] noncomputable def ec99356_1262_1_239 :
    Nat :=
  Nat.mul (nat_lit 1280) ec99356_1262_1_203

@[reducible] noncomputable def ec99356_1262_1_242 :
    Nat :=
  ec99356_1262_1_129 ec99356_1262_1_55

@[reducible] noncomputable def ec99356_1262_1_245 :
    Real → Real :=
  fun (L : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99356_1262_1_192 L)

@[reducible] noncomputable def ec99356_1262_1_248 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22000) ec99356_1262_1_220

@[reducible] noncomputable def ec99356_1262_1_258 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 6842)) ec99356_1262_1_222

@[reducible] noncomputable def ec99356_1262_1_264 :
    Nat :=
  Nat.mul (nat_lit 1280) ec99356_1262_1_242

@[reducible] noncomputable def ec99356_1262_1_265 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22000) ec99356_1262_1_248

@[reducible] noncomputable def ec99356_1262_1_270 :
    Real → Real :=
  fun (L : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99356_1262_1_256 L)

@[reducible] noncomputable def ec99356_1262_1_273 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 268) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 268) ec99356_1262_1_2) :=
  fun (L : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 268) ec99356_1262_1_2 L ec99356_1262_1_172

@[reducible] noncomputable def ec99356_1262_1_276 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22000) ec99356_1262_1_265

@[reducible] noncomputable def ec99356_1262_1_284 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22000) ec99356_1262_1_276

@[reducible] noncomputable def ec99356_1262_1_286 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12808) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12808) ec99356_1262_1_32) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12808) ec99356_1262_1_32 ec99356_1262_1_42 ec99356_1262_1_204

@[reducible] noncomputable def ec99356_1262_1_288 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 22000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22000) ec99356_1262_1_11) :=
  fun (L : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 22000) ec99356_1262_1_11 ec99356_1262_1_78 (ec99356_1262_1_136 L)

@[reducible] noncomputable def ec99356_1262_1_289 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 108) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 108) ec99356_1262_1_26) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 108) ec99356_1262_1_26 ec99356_1262_1_38 ec99356_1262_1_218

@[reducible] noncomputable def ec99356_1262_1_290 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 34068) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 34068) ec99356_1262_1_12) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 34068) ec99356_1262_1_12 ec99356_1262_1_46 ec99356_1262_1_183

@[reducible] noncomputable def ec99356_1262_1_291 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 50700) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 50700) ec99356_1262_1_7) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 50700) ec99356_1262_1_7 ec99356_1262_1_42 ec99356_1262_1_178

@[reducible] noncomputable def ec99356_1262_1_292 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 88616) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 88616) ec99356_1262_1_6) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 88616) ec99356_1262_1_6 ec99356_1262_1_46 ec99356_1262_1_221

@[reducible] noncomputable def ec99356_1262_1_293 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec99356_1262_1_283

@[reducible] noncomputable def ec99356_1262_1_295 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22000) ec99356_1262_1_284

@[reducible] noncomputable def ec99356_1262_1_305 :
    Nat :=
  Nat.add ec99356_1262_1_198 ec99356_1262_1_215

@[reducible] noncomputable def ec99356_1262_1_307 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22000) ec99356_1262_1_295

@[reducible] noncomputable def ec99356_1262_1_313 :
    Nat :=
  Nat.add ec99356_1262_1_239 ec99356_1262_1_212

@[reducible] noncomputable def ec99356_1262_1_317 :
    Nat :=
  Nat.add ec99356_1262_1_219 ec99356_1262_1_236

@[reducible] noncomputable def ec99356_1262_1_318 :
    Nat :=
  Nat.add ec99356_1262_1_230 ec99356_1262_1_188

@[reducible] noncomputable def ec99356_1262_1_324 :
    Nat :=
  ec99356_1262_1_4 ec99356_1262_1_305

@[reducible] noncomputable def ec99356_1262_1_333 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1048576) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1048576) ec99356_1262_1_24) :=
  fun (L : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1048576) ec99356_1262_1_24 (ec99356_1262_1_192 L) ec99356_1262_1_206

@[reducible] noncomputable def ec99356_1262_1_336 :
    Nat :=
  Nat.add ec99356_1262_1_264 ec99356_1262_1_191

@[reducible] noncomputable def ec99356_1262_1_339 :
    Nat :=
  ec99356_1262_1_4 ec99356_1262_1_318

@[reducible] noncomputable def ec99356_1262_1_340 :
    Nat :=
  ec99356_1262_1_4 ec99356_1262_1_317

@[reducible] noncomputable def ec99356_1262_1_352 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5505028) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5505028) ec99356_1262_1_23) :=
  fun (L : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5505028) ec99356_1262_1_23 (ec99356_1262_1_256 L) ec99356_1262_1_187

@[reducible] noncomputable def ec99356_1262_1_353 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1048584) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1048584) ec99356_1262_1_31) :=
  fun (L : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1048584) ec99356_1262_1_31 (ec99356_1262_1_256 L) ec99356_1262_1_208

@[reducible] noncomputable def ec99356_1262_1_356 :
    Real → Real :=
  fun (L : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99356_1262_1_341 L)

@[reducible] noncomputable def ec99356_1262_1_357 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec99356_1262_1_10) :=
  fun (L : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) ec99356_1262_1_10 (ec99356_1262_1_256 L) ec99356_1262_1_176

@[reducible] noncomputable def ec99356_1262_1_361 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 88616) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 88616) ec99356_1262_1_54) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 88616) ec99356_1262_1_54 ec99356_1262_1_38 ec99356_1262_1_292

@[reducible] noncomputable def ec99356_1262_1_362 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12808) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12808) ec99356_1262_1_52) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12808) ec99356_1262_1_52 ec99356_1262_1_43 ec99356_1262_1_286

theorem ec99356_1262_1_363 :
    @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (nat_lit 0) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) ec99356_1262_1_280) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 10) ec99356_1262_1_78)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec99356_1262_1_280 ec99356_1262_1_78 Bool.false (nat_lit 10) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))

@[reducible] noncomputable def ec99356_1262_1_366 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 61440) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 61440) ec99356_1262_1_22) :=
  fun (L : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 61440) ec99356_1262_1_22 (ec99356_1262_1_270 L) ec99356_1262_1_216

@[reducible] noncomputable def ec99356_1262_1_368 :
    Real → Real :=
  fun (L : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99356_1262_1_360 L)

@[reducible] noncomputable def ec99356_1262_1_376 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (L : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1048576) ec99356_1262_1_50 (ec99356_1262_1_333 L)

@[reducible] noncomputable def ec99356_1262_1_386 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) ec99356_1262_1_33) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) ec99356_1262_1_33 ec99356_1262_1_293 ec99356_1262_1_190

@[reducible] noncomputable def ec99356_1262_1_389 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 34068) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 34068) ec99356_1262_1_48) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 34068) ec99356_1262_1_48 ec99356_1262_1_167 ec99356_1262_1_290

@[reducible] noncomputable def ec99356_1262_1_394 :
    Real → Real :=
  fun (L : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99356_1262_1_387 L)

@[reducible] noncomputable def ec99356_1262_1_396 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12808) ec99356_1262_1_93 ec99356_1262_1_362

@[reducible] noncomputable def ec99356_1262_1_408 :
    Nat :=
  Nat.add ec99356_1262_1_258 ec99356_1262_1_340

@[reducible] noncomputable def ec99356_1262_1_410 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec99356_1262_1_64 ec99356_1262_1_386

@[reducible] noncomputable def ec99356_1262_1_414 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 88616) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 88616) ec99356_1262_1_90) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 88616) ec99356_1262_1_90 ec99356_1262_1_43 ec99356_1262_1_361

@[reducible] noncomputable def ec99356_1262_1_423 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 34068) ec99356_1262_1_86 ec99356_1262_1_389

@[reducible] noncomputable def ec99356_1262_1_427 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1048584) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1048584) ec99356_1262_1_53) :=
  fun (L : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1048584) ec99356_1262_1_53 (ec99356_1262_1_192 L) (ec99356_1262_1_353 L)

@[reducible] noncomputable def ec99356_1262_1_428 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 108) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 108) ec99356_1262_1_51) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 108) ec99356_1262_1_51 ec99356_1262_1_293 ec99356_1262_1_289

@[reducible] noncomputable def ec99356_1262_1_429 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec99356_1262_1_60) :=
  fun (L : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) ec99356_1262_1_60 (ec99356_1262_1_192 L) (ec99356_1262_1_357 L)

@[reducible] noncomputable def ec99356_1262_1_430 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 50700) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 50700) ec99356_1262_1_58) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 50700) ec99356_1262_1_58 ec99356_1262_1_293 ec99356_1262_1_291

@[reducible] noncomputable def ec99356_1262_1_431 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 256) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 256) ec99356_1262_1_13) :=
  fun (L : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 256) ec99356_1262_1_13 (ec99356_1262_1_368 L) ec99356_1262_1_211

@[reducible] noncomputable def ec99356_1262_1_432 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 61440) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 61440) ec99356_1262_1_55) :=
  fun (L : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 61440) ec99356_1262_1_55 ec99356_1262_1_167 (ec99356_1262_1_366 L)

@[reducible] noncomputable def ec99356_1262_1_434 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 268) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 268) ec99356_1262_1_47) :=
  fun (L : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 268) ec99356_1262_1_47 (ec99356_1262_1_330 L) (ec99356_1262_1_273 L)

@[reducible] noncomputable def ec99356_1262_1_436 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5505028) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5505028) ec99356_1262_1_63) :=
  fun (L : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5505028) ec99356_1262_1_63 (ec99356_1262_1_270 L) (ec99356_1262_1_352 L)

@[reducible] noncomputable def ec99356_1262_1_438 :
    Nat :=
  Nat.add ec99356_1262_1_336 ec99356_1262_1_324

@[reducible] noncomputable def ec99356_1262_1_440 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 88616) ec99356_1262_1_160 ec99356_1262_1_414

@[reducible] noncomputable def ec99356_1262_1_451 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 108) ec99356_1262_1_84 ec99356_1262_1_428

@[reducible] noncomputable def ec99356_1262_1_458 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (L : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec99356_1262_1_92 (ec99356_1262_1_429 L)

@[reducible] noncomputable def ec99356_1262_1_461 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (L : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1048584) ec99356_1262_1_85 (ec99356_1262_1_427 L)

@[reducible] noncomputable def ec99356_1262_1_466 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 50700) ec99356_1262_1_87 ec99356_1262_1_430

@[reducible] noncomputable def ec99356_1262_1_469 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (L : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 61440) ec99356_1262_1_95 (ec99356_1262_1_432 L)

theorem ec99356_1262_1_474 :
    ∀ (L : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 61440) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 61440) ec99356_1262_1_95 (ec99356_1262_1_432 L) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 61440) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 61440) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 61440) ec99356_1262_1_95 (ec99356_1262_1_432 L) d t :=
  fun (L : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 61440) ec99356_1262_1_95 (ec99356_1262_1_432 L)

theorem ec99356_1262_1_475 :
    ∀ (L : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 61440) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 61440) ec99356_1262_1_95 (ec99356_1262_1_432 L) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 61440) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 61440) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 61440) ec99356_1262_1_95 (ec99356_1262_1_432 L)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99356_1262_1_95 d) :=
  fun (L : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 61440) ec99356_1262_1_95 (ec99356_1262_1_432 L)

theorem ec99356_1262_1_477 :
    ∀ (L : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 61440) ec99356_1262_1_95 (ec99356_1262_1_432 L) ec99356_1262_1_95 (ec99356_1262_1_432 L) :=
  fun (L : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 61440) ec99356_1262_1_95 (ec99356_1262_1_432 L)

theorem ec99356_1262_1_479 :
    ∀ (L : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 61440) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 61440) ec99356_1262_1_95 (ec99356_1262_1_432 L) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 61440) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 61440) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 61440) ec99356_1262_1_95 (ec99356_1262_1_432 L)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99356_1262_1_95 d) :=
  fun (L : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 61440) ec99356_1262_1_95 (ec99356_1262_1_432 L)

theorem ec99356_1262_1_481 :
    ∀ (L x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99356_1262_1_469 L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99356_1262_1_469 L) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99356_1262_1_469 L) (Nat.add k l) Bool.true :=
  fun (L : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec99356_1262_1_469 L)

theorem ec99356_1262_1_482 :
    ∀ (L x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99356_1262_1_469 L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99356_1262_1_469 L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (L : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec99356_1262_1_469 L)

theorem ec99356_1262_1_483 :
    ∀ (L : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99356_1262_1_469 L) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99356_1262_1_469 L) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99356_1262_1_469 L) (Nat.add k l) (Bool.or s t) :=
  fun (L : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec99356_1262_1_469 L)

theorem ec99356_1262_1_484 :
    ∀ (L : Real) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99356_1262_1_469 L) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99356_1262_1_469 L) (Nat.mul (Nat.succ n) k) s :=
  fun (L : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec99356_1262_1_469 L)

@[reducible] noncomputable def ec99356_1262_1_489 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (L : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 268) ec99356_1262_1_88 (ec99356_1262_1_434 L)

@[reducible] noncomputable def ec99356_1262_1_494 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (L : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5505028) ec99356_1262_1_82 (ec99356_1262_1_436 L)

@[reducible] noncomputable def ec99356_1262_1_506 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 22000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22000) ec99356_1262_1_57) :=
  fun (L : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 22000) ec99356_1262_1_57 (ec99356_1262_1_394 L) (ec99356_1262_1_288 L)

@[reducible] noncomputable def ec99356_1262_1_511 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 256) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 256) ec99356_1262_1_66) :=
  fun (L : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 256) ec99356_1262_1_66 (ec99356_1262_1_270 L) (ec99356_1262_1_431 L)

@[reducible] noncomputable def ec99356_1262_1_518 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (L : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 256) ec99356_1262_1_89 (ec99356_1262_1_511 L)

theorem ec99356_1262_1_529 :
    ∀ (L : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) L → @LE.le.{0} Real Real.instLE ec99356_1262_1_124 L :=
  fun (L : Real) (hL : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) L) ↦ ec99356_1262_1_153 ec99356_1262_1_280 L (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe ec99356_1262_1_280 ec99356_1262_1_124 ec99356_1262_1_363) hL

@[reducible] noncomputable def ec99356_1262_1_535 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 22000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22000) ec99356_1262_1_98) :=
  fun (L : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 22000) ec99356_1262_1_98 ec99356_1262_1_293 (ec99356_1262_1_506 L)

@[reducible] noncomputable def ec99356_1262_1_542 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 22000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22000) ec99356_1262_1_148) :=
  fun (L : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 22000) ec99356_1262_1_148 ec99356_1262_1_280 (ec99356_1262_1_535 L)

@[reducible] noncomputable def ec99356_1262_1_545 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 22000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22000) ec99356_1262_1_220) :=
  fun (L : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 22000) ec99356_1262_1_220 (ec99356_1262_1_245 L) (ec99356_1262_1_542 L)

theorem ec99356_1262_1_554 :
    ∀ (L : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 61440) ec99356_1262_1_95 (ec99356_1262_1_432 L) ec99356_1262_1_55 (ec99356_1262_1_366 L) :=
  fun (L : Real) ↦ ec99356_1262_1_474 L ec99356_1262_1_55 ec99356_1262_1_167 (ec99356_1262_1_366 L) (ec99356_1262_1_477 L)

@[reducible] noncomputable def ec99356_1262_1_556 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 22000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22000) ec99356_1262_1_248) :=
  fun (L : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 22000) ec99356_1262_1_248 L (ec99356_1262_1_545 L)

@[reducible] noncomputable def ec99356_1262_1_562 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 22000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22000) ec99356_1262_1_265) :=
  fun (L : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 22000) ec99356_1262_1_265 (ec99356_1262_1_356 L) (ec99356_1262_1_556 L)

theorem ec99356_1262_1_572 :
    ∀ (L : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 61440) ec99356_1262_1_95 (ec99356_1262_1_432 L) ec99356_1262_1_22 ec99356_1262_1_216 :=
  fun (L : Real) ↦ ec99356_1262_1_474 L ec99356_1262_1_22 (ec99356_1262_1_270 L) ec99356_1262_1_216 (ec99356_1262_1_554 L)

@[reducible] noncomputable def ec99356_1262_1_574 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 22000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22000) ec99356_1262_1_276) :=
  fun (L : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 22000) ec99356_1262_1_276 (ec99356_1262_1_330 L) (ec99356_1262_1_562 L)

@[reducible] noncomputable def ec99356_1262_1_578 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 22000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22000) ec99356_1262_1_284) :=
  fun (L : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 22000) ec99356_1262_1_284 (ec99356_1262_1_368 L) (ec99356_1262_1_574 L)

theorem ec99356_1262_1_579 :
    ∀ (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 61440) ec99356_1262_1_95 (ec99356_1262_1_432 L)) ec99356_1262_1_78 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99356_1262_1_95 (nat_lit 1)) :=
  fun (L : Real) ↦ ec99356_1262_1_479 L (nat_lit 1) ec99356_1262_1_78 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 61440)) (ec99356_1262_1_572 L)

@[reducible] noncomputable def ec99356_1262_1_581 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 22000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22000) ec99356_1262_1_295) :=
  fun (L : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 22000) ec99356_1262_1_295 (ec99356_1262_1_270 L) (ec99356_1262_1_578 L)

@[reducible] noncomputable def ec99356_1262_1_588 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (L : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 22000) ec99356_1262_1_307 (ec99356_1262_1_581 L)

end OAI.NumberTheory.EffectiveVojta.Obstruction.Probe
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_CongruentLabels
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Choosing helpers

Construction of the fixed inputs for the obstruction. The helpers are chosen only once:
there is no dependence here on the probe degree parameter or on the auxiliary Witt prime.
-/

noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement

open Real (exp log)

@[reducible] noncomputable def ec56481_1645_1_44 :
    Nat → Real :=
  fun (ℓ : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec56481_1645_1_21 ℓ)

@[reducible] noncomputable def ec56481_1645_1_62 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec56481_1645_1_41

@[reducible] noncomputable def ec56481_1645_1_64 :
    Nat → Real :=
  fun (ℓ : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec56481_1645_1_44 ℓ)

@[reducible] noncomputable def ec56481_1645_1_137 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@OfNat.ofNat.{0} Real (nat_lit 2) (@instOfNatAtLeastTwo.{0} Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))

@[reducible] noncomputable def ec56481_1645_1_149 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec56481_1645_1_137

@[reducible] noncomputable def ec56481_1975_1_77 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000000000000) ec56481_1975_1_60

@[reducible] noncomputable def ec56481_1975_1_80 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 655359999998951424) ec56481_1975_1_60

@[reducible] noncomputable def ec56481_1975_1_83 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec56481_1975_1_60

@[reducible] noncomputable def ec56481_1975_1_86 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000000000) ec56481_1975_1_60

@[reducible] noncomputable def ec56481_1975_1_165 :
    Real :=
  @OfNat.ofNat.{0} Real (nat_lit 2) (@instOfNatAtLeastTwo.{0} Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))

@[reducible] noncomputable def ec56481_1975_1_180 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec56481_1975_1_165

@[reducible] noncomputable def ec56481_1975_1_190 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec56481_1975_1_180

@[reducible] noncomputable def ec56481_1975_1_203 :
    Real → Real :=
  ec56481_1975_1_65 ec56481_1975_1_165

@[reducible] noncomputable def ec56481_2270_1_17 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (nat_lit 1)

@[reducible] noncomputable def ec56481_2270_1_18 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 6) (nat_lit 1)

@[reducible] noncomputable def ec56481_2270_1_20 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 3) (nat_lit 1)

@[reducible] noncomputable def ec56481_2270_1_23 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (nat_lit 1)

@[reducible] noncomputable def ec56481_2270_1_24 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 10) (nat_lit 1)

@[reducible] noncomputable def ec56481_2270_1_65 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@OfNat.ofNat.{0} Real (nat_lit 2) (@instOfNatAtLeastTwo.{0} Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc ec56481_2270_1_26))))

@[reducible] noncomputable def ec56481_2270_1_67 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec56481_2270_1_61

namespace Labels

variable {g}

section

@[reducible] noncomputable def ec56481_3462_1_6 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 2) (nat_lit 1)

@[reducible] noncomputable def ec56481_3462_1_7 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 10000000000) (nat_lit 1)

@[reducible] noncomputable def ec56481_3462_1_8 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 9765625) (nat_lit 1)

@[reducible] noncomputable def ec56481_3462_1_9 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 5) (nat_lit 1)

@[reducible] noncomputable def ec56481_3462_1_15 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec56481_3462_1_6

@[reducible] noncomputable def ec56481_3462_1_42 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@OfNat.ofNat.{0} Real (nat_lit 2) (@instOfNatAtLeastTwo.{0} Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))

@[reducible] noncomputable def ec56481_3462_1_70 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true ec56481_3462_1_66

@[reducible] noncomputable def ec56481_4011_1_6 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 5) (nat_lit 1)

@[reducible] noncomputable def ec56481_4011_1_7 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 9765625) (nat_lit 1)

@[reducible] noncomputable def ec56481_4011_1_9 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 10000000000) (nat_lit 1)

@[reducible] noncomputable def ec56481_4011_1_10 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 2) (nat_lit 1)

@[reducible] noncomputable def ec56481_4011_1_19 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec56481_4011_1_10

@[reducible] noncomputable def ec56481_4011_1_46 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@OfNat.ofNat.{0} Real (nat_lit 2) (@instOfNatAtLeastTwo.{0} Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))

@[reducible] noncomputable def ec56481_4011_1_74 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true ec56481_4011_1_70

@[reducible] noncomputable def ec56481_4104_1_19 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (nat_lit 1)

@[reducible] noncomputable def ec56481_4104_1_36 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec56481_4104_1_19

@[reducible] noncomputable def ec56481_4104_1_38 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec56481_4104_1_19

@[reducible] noncomputable def ec56481_4104_1_58 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec56481_4104_1_35

@[reducible] noncomputable def ec56481_4104_1_60 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 7) ec56481_4104_1_35

@[reducible] noncomputable def ec56481_4104_1_132 :
    Real :=
  @OfNat.ofNat.{0} Real (nat_lit 2) (@instOfNatAtLeastTwo.{0} Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))

@[reducible] noncomputable def ec56481_4104_1_143 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec56481_4104_1_132

@[reducible] noncomputable def ec56481_4104_1_147 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec56481_4104_1_143

@[reducible] noncomputable def ec56481_4104_1_148 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec56481_4104_1_143

@[reducible] noncomputable def ec56481_4104_1_162 :
    Real → Real :=
  ec56481_4104_1_46 ec56481_4104_1_132

end

end Labels

end OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_ElementaryTransport
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Elementary transport on padded encodings

A corrected Hermite move yields transports in both directions on
the padded lists, with congruence at every helper.
-/

noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad

open Real

variable {L f : ℝ}

@[reducible] noncomputable def ec82752_1634_1_164 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 263925) ec82752_1634_1_124

@[reducible] noncomputable def ec82752_1634_1_165 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18446744073709551616) ec82752_1634_1_124

@[reducible] noncomputable def ec82752_1634_1_168 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3519) ec82752_1634_1_124

@[reducible] noncomputable def ec82752_1634_1_176 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 61479) ec82752_1634_1_124

@[reducible] noncomputable def ec82752_1634_1_178 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 7) ec82752_1634_1_124

@[reducible] noncomputable def ec82752_1634_1_179 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 20493) ec82752_1634_1_124

@[reducible] noncomputable def ec82752_1634_1_186 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec82752_1634_1_124

@[reducible] noncomputable def ec82752_1634_1_189 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec82752_1634_1_124

theorem ec82752_1634_1_319 :
    @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 1000000) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 15625) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.false (nat_lit 1000000) (nat_lit 6) (nat_lit 2) (nat_lit 15625) (@Eq.refl.{1} Bool Bool.true) (@Eq.refl.{1} Bool Bool.true)

theorem ec82752_1634_1_478 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@Nat.cast.{0} Real Real.instNatCast ec82752_1634_1_475) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) Bool.false ec82752_1634_1_475 (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat ec82752_1634_1_475

theorem ec82752_1634_1_905 :
    @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec82752_1634_1_503) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 1000000) (nat_lit 1)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.liftUnit Bool.false ec82752_1634_1_503 Bool.false (nat_lit 1000000) (nat_lit 1) ec82752_1634_1_478

@[reducible] noncomputable def ec82752_2503_1_89 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18446744073709551616) ec82752_2503_1_62

@[reducible] noncomputable def ec82752_2503_1_90 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 61479) ec82752_2503_1_62

@[reducible] noncomputable def ec82752_2503_1_93 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 20493) ec82752_2503_1_62

@[reducible] noncomputable def ec82752_2503_1_94 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 7) ec82752_2503_1_62

@[reducible] noncomputable def ec82752_2503_1_101 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3519) ec82752_2503_1_62

@[reducible] noncomputable def ec82752_2503_1_106 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 263925) ec82752_2503_1_62

@[reducible] noncomputable def ec82752_2503_1_107 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec82752_2503_1_62

@[reducible] noncomputable def ec82752_2503_1_173 :
    Int → Int :=
  ec82752_2503_1_86 ec82752_2503_1_45

@[reducible] noncomputable def ec82752_2503_1_236 :
    Real → Real :=
  fun (f : Real) ↦ ec82752_2503_1_174 f (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))

theorem ec82752_2503_1_266 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@Nat.cast.{0} Real Real.instNatCast ec82752_2503_1_258) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) Bool.false ec82752_2503_1_258 (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat ec82752_2503_1_258

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_PaddedPath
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

open Real

variable {L : ℝ}

@[reducible] noncomputable def ec27420_2864_1_94 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 61479) ec27420_2864_1_62

@[reducible] noncomputable def ec27420_2864_1_95 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec27420_2864_1_62

@[reducible] noncomputable def ec27420_2864_1_99 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec27420_2864_1_62

@[reducible] noncomputable def ec27420_2864_1_101 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 7) ec27420_2864_1_62

@[reducible] noncomputable def ec27420_2864_1_104 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3519) ec27420_2864_1_62

@[reducible] noncomputable def ec27420_2864_1_105 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec27420_2864_1_62

@[reducible] noncomputable def ec27420_2864_1_109 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 263925) ec27420_2864_1_62

@[reducible] noncomputable def ec27420_2864_1_111 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 20493) ec27420_2864_1_62

@[reducible] noncomputable def ec27420_2864_1_113 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18446744073709551616) ec27420_2864_1_62

theorem ec27420_2864_1_300 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@Nat.cast.{0} Real Real.instNatCast ec27420_2864_1_285) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) Bool.false ec27420_2864_1_285 (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat ec27420_2864_1_285

@[reducible] noncomputable def ec27420_3653_1_32 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec27420_3653_1_25

theorem ec27420_3653_1_67 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@Nat.cast.{0} Real Real.instNatCast ec27420_3653_1_62) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) Bool.false ec27420_3653_1_62 (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat ec27420_3653_1_62

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_TransportSchedule
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Bounds along the geometric sequence of box scales

At scale `u` the allowance `costBound` is `(u/H)^(1/10000)`. On the interval
from `span P 387` to `20 * H / K` it is small enough for Hermite
interpolation and large enough for congruence correction. Its increase
in a single expansion step covers the square of its current value.
This bounds the sum of all previous transport costs.
-/

section
noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport

open Real

@[reducible] noncomputable def ec91734_1105_1_62 :
    Nat → Bool :=
  Nat.ble ec91734_1105_1_53

@[reducible] noncomputable def ec91734_1105_1_90 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 8000000) ec91734_1105_1_56

@[reducible] noncomputable def ec91734_1105_1_93 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000000) ec91734_1105_1_56

@[reducible] noncomputable def ec91734_1105_1_94 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 297) ec91734_1105_1_56

@[reducible] noncomputable def ec91734_1105_1_95 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 891) ec91734_1105_1_56

@[reducible] noncomputable def ec91734_1105_1_99 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec91734_1105_1_56

@[reducible] noncomputable def ec91734_1105_1_100 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1275) ec91734_1105_1_56

@[reducible] noncomputable def ec91734_1105_1_101 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) ec91734_1105_1_56

@[reducible] noncomputable def ec91734_1105_1_109 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1467) ec91734_1105_1_56

@[reducible] noncomputable def ec91734_1105_1_124 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec91734_1105_1_109

@[reducible] noncomputable def ec91734_1105_1_251 :
    Real → Real → Real :=
  fun (u x : Real) ↦ ec91734_1105_1_30 (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real (@GroupWithZero.toDivInvMonoid.{0} Real ec91734_1105_1_84))) x u

theorem ec91734_1105_1_267 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@Nat.cast.{0} Real Real.instNatCast ec91734_1105_1_262) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) Bool.false ec91734_1105_1_262 (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat ec91734_1105_1_262

@[reducible] noncomputable def ec91734_1105_1_291 :
    Real → Real :=
  fun (x : Real) ↦ ec91734_1105_1_77 ec91734_1105_1_250 x

theorem ec91734_1105_1_339 :
    @LT.lt.{0} Real (@Preorder.toLT.{0} Real (@PartialOrder.toPreorder.{0} Real Real.partialOrder)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real Real.semiring)))) ec91734_1105_1_56 :=
  @Mathlib.Meta.Positivity.pos_of_isNat.{0} Real ec91734_1105_1_56 (nat_lit 1) Real.semiring Real.partialOrder Real.instIsOrderedRing Real.instNontrivial (@ec91734_1105_1_71 ec91734_1105_1_56 (nat_lit 1) (@Nat.cast_one.{0} Real ec91734_1105_1_45)) (@Eq.refl.{1} Bool (ec91734_1105_1_62 (nat_lit 1)))

theorem ec91734_1105_1_384 :
    @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (nat_lit 0) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) ec91734_1105_1_280) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 1000000) ec91734_1105_1_56)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec91734_1105_1_280 ec91734_1105_1_56 Bool.false (nat_lit 1000000) (nat_lit 0) ec91734_1105_1_267

@[reducible] noncomputable def ec91734_1105_1_519 :
    Real → Real → Real :=
  fun (u x : Real) ↦ ec91734_1105_1_251 u x

@[reducible] noncomputable def ec91734_1105_1_522 :
    Real → Real → Real :=
  fun (u x : Real) ↦ ec91734_1105_1_251 u x

@[reducible] noncomputable def ec91734_1105_1_533 :
    Real → Real → Real :=
  fun (u x : Real) ↦ ec91734_1105_1_522 u x

namespace Range

variable {P}
  {u : ℝ}

@[reducible] noncomputable def ec91734_1896_1_31 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec91734_1896_1_24

theorem ec91734_1896_1_57 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@Nat.cast.{0} Real Real.instNatCast ec91734_1896_1_55) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) Bool.false ec91734_1896_1_55 (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat ec91734_1896_1_55

@[reducible] noncomputable def ec91734_1974_1_37 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec91734_1974_1_29

theorem ec91734_1974_1_68 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@Nat.cast.{0} Real Real.instNatCast ec91734_1974_1_65) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) Bool.false ec91734_1974_1_65 (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat ec91734_1974_1_65

@[reducible] noncomputable def ec91734_2081_1_32 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec91734_2081_1_25

theorem ec91734_2081_1_59 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@Nat.cast.{0} Real Real.instNatCast ec91734_2081_1_54) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) Bool.false ec91734_2081_1_54 (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat ec91734_2081_1_54

@[reducible] noncomputable def ec91734_2190_1_58 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec91734_2190_1_38

theorem ec91734_2190_1_98 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@Nat.cast.{0} Real Real.instNatCast ec91734_2190_1_93) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) Bool.false ec91734_2190_1_93 (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat ec91734_2190_1_93

@[reducible] noncomputable def ec91734_2311_1_121 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 61479) ec91734_2311_1_77

@[reducible] noncomputable def ec91734_2311_1_125 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18446744073709551616) ec91734_2311_1_77

@[reducible] noncomputable def ec91734_2311_1_128 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec91734_2311_1_77

@[reducible] noncomputable def ec91734_2311_1_132 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec91734_2311_1_77

@[reducible] noncomputable def ec91734_2311_1_133 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 7) ec91734_2311_1_77

@[reducible] noncomputable def ec91734_2311_1_134 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3519) ec91734_2311_1_77

@[reducible] noncomputable def ec91734_2311_1_138 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec91734_2311_1_77

@[reducible] noncomputable def ec91734_2311_1_139 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 20493) ec91734_2311_1_77

@[reducible] noncomputable def ec91734_2311_1_142 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 206150144) ec91734_2311_1_77

@[reducible] noncomputable def ec91734_2311_1_143 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 404685) ec91734_2311_1_77

@[reducible] noncomputable def ec91734_2311_1_150 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec91734_2311_1_142

theorem ec91734_2311_1_240 :
    @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 1000000) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 15625) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.false (nat_lit 1000000) (nat_lit 6) (nat_lit 2) (nat_lit 15625) (@Eq.refl.{1} Bool Bool.true) (@Eq.refl.{1} Bool Bool.true)

theorem ec91734_2311_1_357 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@Nat.cast.{0} Real Real.instNatCast ec91734_2311_1_341) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) Bool.false ec91734_2311_1_341 (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat ec91734_2311_1_341

theorem ec91734_2311_1_584 :
    @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec91734_2311_1_368) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 1000000) (nat_lit 1)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.liftUnit Bool.false ec91734_2311_1_368 Bool.false (nat_lit 1000000) (nat_lit 1) ec91734_2311_1_357

@[reducible] noncomputable def ec91734_2524_1_1 :
    Real → Real :=
  fun (u : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) u

@[reducible] noncomputable def ec91734_2524_1_93 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 7) ec91734_2524_1_59

@[reducible] noncomputable def ec91734_2524_1_94 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec91734_2524_1_59

@[reducible] noncomputable def ec91734_2524_1_98 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 206150144) ec91734_2524_1_59

@[reducible] noncomputable def ec91734_2524_1_105 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 20493) ec91734_2524_1_59

@[reducible] noncomputable def ec91734_2524_1_106 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 61479) ec91734_2524_1_59

@[reducible] noncomputable def ec91734_2524_1_111 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3519) ec91734_2524_1_59

@[reducible] noncomputable def ec91734_2524_1_113 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec91734_2524_1_59

@[reducible] noncomputable def ec91734_2524_1_115 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec91734_2524_1_59

@[reducible] noncomputable def ec91734_2524_1_116 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18446744073709551616) ec91734_2524_1_59

@[reducible] noncomputable def ec91734_2524_1_117 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 404685) ec91734_2524_1_59

@[reducible] noncomputable def ec91734_2524_1_135 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec91734_2524_1_98

theorem ec91734_2524_1_300 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@Nat.cast.{0} Real Real.instNatCast ec91734_2524_1_296) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) Bool.false ec91734_2524_1_296 (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat ec91734_2524_1_296

theorem ec91734_2642_1_37 :
    ∀ (u : Real), @Eq.{1} Real (ec91734_2642_1_25 u) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec91734_2642_1_25 u) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne))) :=
  fun (u : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec91734_2642_1_25 u)

@[reducible] noncomputable def ec91734_2642_1_64 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec91734_2642_1_45

@[reducible] noncomputable def ec91734_2642_1_96 :
    Real → Real :=
  fun (u : Real) ↦ ec91734_2642_1_81 u ec91734_2642_1_45

theorem ec91734_2642_1_109 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@Nat.cast.{0} Real Real.instNatCast ec91734_2642_1_108) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) Bool.false ec91734_2642_1_108 (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat ec91734_2642_1_108

@[reducible] noncomputable def ec91734_2864_1_210 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 404685) ec91734_2864_1_134

@[reducible] noncomputable def ec91734_2864_1_212 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 206150144) ec91734_2864_1_134

@[reducible] noncomputable def ec91734_2864_1_213 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1345061248) ec91734_2864_1_134

@[reducible] noncomputable def ec91734_2864_1_220 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec91734_2864_1_134

@[reducible] noncomputable def ec91734_2864_1_221 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec91734_2864_1_134

@[reducible] noncomputable def ec91734_2864_1_226 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 20493) ec91734_2864_1_134

@[reducible] noncomputable def ec91734_2864_1_227 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18446744073709551616) ec91734_2864_1_134

@[reducible] noncomputable def ec91734_2864_1_229 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 833) ec91734_2864_1_134

@[reducible] noncomputable def ec91734_2864_1_234 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 61479) ec91734_2864_1_134

@[reducible] noncomputable def ec91734_2864_1_235 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 7749) ec91734_2864_1_134

@[reducible] noncomputable def ec91734_2864_1_244 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3519) ec91734_2864_1_134

@[reducible] noncomputable def ec91734_2864_1_245 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 7) ec91734_2864_1_134

@[reducible] noncomputable def ec91734_2864_1_247 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 263925) ec91734_2864_1_134

@[reducible] noncomputable def ec91734_2864_1_250 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec91734_2864_1_134

@[reducible] noncomputable def ec91734_2864_1_251 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10549251) ec91734_2864_1_134

@[reducible] noncomputable def ec91734_2864_1_262 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec91734_2864_1_213

@[reducible] noncomputable def ec91734_2864_1_309 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec91734_2864_1_235

@[reducible] noncomputable def ec91734_2864_1_319 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec91734_2864_1_212

theorem ec91734_2864_1_476 :
    @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 1000000) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 15625) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.false (nat_lit 1000000) (nat_lit 6) (nat_lit 2) (nat_lit 15625) (@Eq.refl.{1} Bool Bool.true) (@Eq.refl.{1} Bool Bool.true)

theorem ec91734_2864_1_703 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@Nat.cast.{0} Real Real.instNatCast ec91734_2864_1_691) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) Bool.false ec91734_2864_1_691 (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat ec91734_2864_1_691

theorem ec91734_2864_1_1125 :
    @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec91734_2864_1_754) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 1000000) (nat_lit 1)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.liftUnit Bool.false ec91734_2864_1_754 Bool.false (nat_lit 1000000) (nat_lit 1) ec91734_2864_1_703

@[reducible] noncomputable def ec91734_3117_1_132 :
    Real :=
  ec91734_3117_1_5 (@Zero.toOfNat0.{0} Real Real.instZero)

theorem ec91734_3117_1_143 :
    ∀ {n e1 e2 t1 t2 : Real}, @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@Ring.toSemiring.{0} Real ec91734_3117_1_97)))) n e1) t1 → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@Ring.toSemiring.{0} Real ec91734_3117_1_97)))) n e2) t2 → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@Ring.toSemiring.{0} Real ec91734_3117_1_97)))) n (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@Ring.toSemiring.{0} Real ec91734_3117_1_97)))) e1 e2)) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@Ring.toSemiring.{0} Real ec91734_3117_1_97)))) t1 t2) :=
  @Mathlib.Tactic.CancelDenoms.add_subst.{0} Real ec91734_3117_1_97

theorem ec91734_3117_1_164 :
    ∀ {n e1 e2 t1 t2 : Real}, @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@Ring.toSemiring.{0} Real ec91734_3117_1_97)))) n e1) t1 → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@Ring.toSemiring.{0} Real ec91734_3117_1_97)))) n e2) t2 → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@Ring.toSemiring.{0} Real ec91734_3117_1_97)))) n (@HSub.hSub.{0, 0, 0} Real Real Real (@instHSub.{0} Real (@SubNegMonoid.toSub.{0} Real (@AddGroup.toSubNegMonoid.{0} Real (@AddGroupWithOne.toAddGroup.{0} Real (@Ring.toAddGroupWithOne.{0} Real ec91734_3117_1_97))))) e1 e2)) (@HSub.hSub.{0, 0, 0} Real Real Real (@instHSub.{0} Real (@SubNegMonoid.toSub.{0} Real (@AddGroup.toSubNegMonoid.{0} Real (@AddGroupWithOne.toAddGroup.{0} Real (@Ring.toAddGroupWithOne.{0} Real ec91734_3117_1_97))))) t1 t2) :=
  @Mathlib.Tactic.CancelDenoms.sub_subst.{0} Real ec91734_3117_1_97

theorem ec91734_3117_1_170 :
    ∀ {a : Real} {n : Nat}, @Mathlib.Meta.NormNum.IsInt.{0} Real ec91734_3117_1_124 a (Int.ofNat n) → @Mathlib.Meta.NormNum.IsNat.{0} Real (@AddGroupWithOne.toAddMonoidWithOne.{0} Real (@Ring.toAddGroupWithOne.{0} Real ec91734_3117_1_124)) a n :=
  @Mathlib.Meta.NormNum.IsInt.to_isNat.{0} Real ec91734_3117_1_124

@[reducible] noncomputable def ec91734_3117_1_171 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 206150144) ec91734_3117_1_113

@[reducible] noncomputable def ec91734_3117_1_174 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3519) ec91734_3117_1_113

@[reducible] noncomputable def ec91734_3117_1_176 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 20493) ec91734_3117_1_113

@[reducible] noncomputable def ec91734_3117_1_180 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 404685) ec91734_3117_1_113

@[reducible] noncomputable def ec91734_3117_1_183 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 7) ec91734_3117_1_113

theorem ec91734_3117_1_185 :
    ∀ {a : Real} {n : Nat}, @Mathlib.Meta.NormNum.IsNat.{0} Real (@AddGroupWithOne.toAddMonoidWithOne.{0} Real (@Ring.toAddGroupWithOne.{0} Real ec91734_3117_1_124)) a n → @Mathlib.Meta.NormNum.IsInt.{0} Real ec91734_3117_1_124 a (Int.ofNat n) :=
  @Mathlib.Meta.NormNum.IsNat.to_isInt.{0} Real ec91734_3117_1_124

@[reducible] noncomputable def ec91734_3117_1_189 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec91734_3117_1_113

theorem ec91734_3117_1_192 :
    ∀ (n : Int), @Mathlib.Meta.NormNum.IsInt.{0} Real ec91734_3117_1_124 (@Int.rawCast.{0} Real ec91734_3117_1_124 n) n :=
  @Mathlib.Meta.NormNum.IsInt.of_raw.{0} Real ec91734_3117_1_124

@[reducible] noncomputable def ec91734_3117_1_196 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 61479) ec91734_3117_1_113

@[reducible] noncomputable def ec91734_3117_1_209 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec91734_3117_1_171

theorem ec91734_3117_1_213 :
    ∀ {a : Real} {n : Nat}, @Mathlib.Meta.NormNum.IsNNRat.{0} Real ec91734_3117_1_146 a n (nat_lit 1) → @Mathlib.Meta.NormNum.IsNat.{0} Real (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} Real (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Real (@Semiring.toNonAssocSemiring.{0} Real ec91734_3117_1_146))) a n :=
  @Mathlib.Meta.NormNum.IsNNRat.to_isNat.{0} Real ec91734_3117_1_146

theorem ec91734_3117_1_222 :
    ∀ {a : Real} {n : Nat}, @Mathlib.Meta.NormNum.IsNat.{0} Real (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} Real (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Real (@Semiring.toNonAssocSemiring.{0} Real ec91734_3117_1_146))) a n → @Mathlib.Meta.NormNum.IsNNRat.{0} Real ec91734_3117_1_146 a n (nat_lit 1) :=
  @Mathlib.Meta.NormNum.IsNat.to_isNNRat.{0} Real ec91734_3117_1_146

theorem ec91734_3117_1_246 :
    @Mathlib.Meta.NormNum.IsInt.{0} Real ec91734_3117_1_124 (@Int.rawCast.{0} Real ec91734_3117_1_124 (Int.negOfNat (nat_lit 10000))) (Int.negOfNat (nat_lit 10000)) :=
  ec91734_3117_1_192 (Int.negOfNat (nat_lit 10000))

theorem ec91734_3117_1_251 :
    @Mathlib.Meta.NormNum.IsInt.{0} Real ec91734_3117_1_124 (@Int.rawCast.{0} Real ec91734_3117_1_124 (Int.negOfNat (nat_lit 1))) (Int.negOfNat (nat_lit 1)) :=
  ec91734_3117_1_192 (Int.negOfNat (nat_lit 1))

theorem ec91734_3117_1_263 :
    ∀ (n : Nat), @Mathlib.Meta.NormNum.IsNat.{0} Real ec91734_3117_1_241 (@Nat.rawCast.{0} Real ec91734_3117_1_241 n) n :=
  @Mathlib.Meta.NormNum.IsNat.of_raw.{0} Real ec91734_3117_1_241

theorem ec91734_3117_1_306 :
    @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 1000000) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 15625) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.false (nat_lit 1000000) (nat_lit 6) (nat_lit 2) (nat_lit 15625) (@Eq.refl.{1} Bool Bool.true) (@Eq.refl.{1} Bool Bool.true)

theorem ec91734_3117_1_311 :
    @Mathlib.Meta.NormNum.IsNat.{0} Real ec91734_3117_1_241 (@Nat.rawCast.{0} Real ec91734_3117_1_241 (nat_lit 10000)) (nat_lit 10000) :=
  ec91734_3117_1_263 (nat_lit 10000)

theorem ec91734_3117_1_314 :
    @Mathlib.Meta.NormNum.IsNat.{0} Real ec91734_3117_1_241 (@Nat.rawCast.{0} Real ec91734_3117_1_241 (nat_lit 1)) (nat_lit 1) :=
  ec91734_3117_1_263 (nat_lit 1)

@[reducible] noncomputable def ec91734_3117_1_316 :
    Real :=
  ec91734_3117_1_5 (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real ec91734_3117_1_44)))

@[reducible] noncomputable def ec91734_3117_1_346 :
    InvOneClass.{0} Real :=
  @DivInvOneMonoid.toInvOneClass.{0} Real (@DivisionMonoid.toDivInvOneMonoid.{0} Real (@GroupWithZero.toDivisionMonoid.{0} Real ec91734_3117_1_161))

theorem ec91734_3117_1_355 :
    @Eq.{1} Nat ec91734_3117_1_318 ec91734_3117_1_318 :=
  @rfl.{1} Nat ec91734_3117_1_318

theorem ec91734_3117_1_364 :
    ∀ {b₃ c : Real} (b₁ : Real) (b₂ : Nat), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) ec91734_3117_1_313 b₃) c → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) ec91734_3117_1_313 (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) b₁ b₂) b₃)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) b₁ b₂) c) :=
  @ec91734_3117_1_30 ec91734_3117_1_313

theorem ec91734_3117_1_367 :
    @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) ec91734_3117_1_308 (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) :=
  ec91734_3117_1_2 ec91734_3117_1_308

theorem ec91734_3117_1_371 :
    ∀ {b₁ b₂ c₁ c₂ d : Real}, @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) ec91734_3117_1_308 b₁) c₁ → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) ec91734_3117_1_308 b₂) c₂ → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) c₁ (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) c₂) d → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) ec91734_3117_1_308 (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) b₁ b₂)) d :=
  @ec91734_3117_1_41 ec91734_3117_1_308

theorem ec91734_3117_1_374 :
    @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) ec91734_3117_1_313 (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) :=
  ec91734_3117_1_2 ec91734_3117_1_313

theorem ec91734_3117_1_375 :
    @Eq.{1} (Real → Real → Real) ec91734_3117_1_296 ec91734_3117_1_296 :=
  ec91734_3117_1_65 ec91734_3117_1_296

theorem ec91734_3117_1_376 :
    ∀ {b c : Real} (a₁ : Real), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) ec91734_3117_1_315 b) c → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) a₁ ec91734_3117_1_315) b) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) a₁ c) :=
  @ec91734_3117_1_50 ec91734_3117_1_315

@[reducible] noncomputable def ec91734_3117_1_377 :
    Real → Real → Real :=
  ec91734_3117_1_69 (@instHSub.{0} Real (@SubNegMonoid.toSub.{0} Real (@AddGroup.toSubNegMonoid.{0} Real (@AddGroupWithOne.toAddGroup.{0} Real ec91734_3117_1_60))))

theorem ec91734_3117_1_379 :
    ∀ {b₁ b₂ c₁ c₂ d : Real}, @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) ec91734_3117_1_313 b₁) c₁ → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) ec91734_3117_1_313 b₂) c₂ → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) c₁ (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) c₂) d → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) ec91734_3117_1_313 (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) b₁ b₂)) d :=
  @ec91734_3117_1_41 ec91734_3117_1_313

theorem ec91734_3117_1_383 :
    @Eq.{1} (Real → Real → Real) ec91734_3117_1_350 ec91734_3117_1_350 :=
  ec91734_3117_1_65 ec91734_3117_1_350

theorem ec91734_3117_1_389 :
    @Eq.{1} Real (ec91734_3117_1_3 (ec91734_3117_1_1 ec91734_3117_1_153 (Mathlib.Meta.NormNum.instAtLeastTwo (nat_lit 9998)))) (ec91734_3117_1_3 (ec91734_3117_1_1 ec91734_3117_1_153 (Mathlib.Meta.NormNum.instAtLeastTwo (nat_lit 9998)))) :=
  @Eq.refl.{1} Real (ec91734_3117_1_3 (ec91734_3117_1_1 ec91734_3117_1_153 (Mathlib.Meta.NormNum.instAtLeastTwo (nat_lit 9998))))

theorem ec91734_3117_1_390 :
    @Eq.{1} (Real → Real → Real) ec91734_3117_1_325 ec91734_3117_1_325 :=
  ec91734_3117_1_65 ec91734_3117_1_325

@[reducible] noncomputable def ec91734_3117_1_399 :
    Real → Real → Real :=
  ec91734_3117_1_70 (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@Ring.toSemiring.{0} Real ec91734_3117_1_124))))

theorem ec91734_3117_1_400 :
    ∀ {a b : Real} {a' b' c : Nat}, @Eq.{1} (Real → Real → Real) ec91734_3117_1_325 (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real ec91734_3117_1_8)))) → @Mathlib.Meta.NormNum.IsNat.{0} Real (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} Real (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Real (@Semiring.toNonAssocSemiring.{0} Real ec91734_3117_1_8))) a a' → @Mathlib.Meta.NormNum.IsNat.{0} Real (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} Real (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Real (@Semiring.toNonAssocSemiring.{0} Real ec91734_3117_1_8))) b b' → @Eq.{1} Nat (Nat.mul a' b') c → @Mathlib.Meta.NormNum.IsNat.{0} Real (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} Real (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Real (@Semiring.toNonAssocSemiring.{0} Real ec91734_3117_1_8))) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real ec91734_3117_1_8))) a b) c :=
  @Mathlib.Meta.NormNum.isNat_mul.{0} Real ec91734_3117_1_8 ec91734_3117_1_325

@[reducible] noncomputable def ec91734_3117_1_415 :
    Real :=
  ec91734_3117_1_47 (@One.toOfNat1.{0} Real (@InvOneClass.toOne.{0} Real ec91734_3117_1_346))

@[reducible] noncomputable def ec91734_3117_1_418 :
    Real → Real → Real :=
  ec91734_3117_1_70 (@instHMul.{0} Real (@inferInstance.{1} (Mul.{0} Real) ec91734_3117_1_282))

@[reducible] noncomputable def ec91734_3117_1_420 :
    Real → Real :=
  @Neg.neg.{0} Real (@NegZeroClass.toNeg.{0} Real (@SubNegZeroMonoid.toNegZeroClass.{0} Real (@SubtractionMonoid.toSubNegZeroMonoid.{0} Real (@SubtractionCommMonoid.toSubtractionMonoid.{0} Real (@AddCommGroup.toDivisionAddCommMonoid.{0} Real (@Ring.toAddCommGroup.{0} Real ec91734_3117_1_124))))))

theorem ec91734_3117_1_425 :
    @Mathlib.Meta.NormNum.IsNat.{0} Real ec91734_3117_1_101 ec91734_3117_1_113 (nat_lit 1) :=
  @ec91734_3117_1_147 ec91734_3117_1_113 (nat_lit 1) ec91734_3117_1_154

theorem ec91734_3117_1_427 :
    ∀ {a b : Real} {a' b' c : Int}, @Eq.{1} (Real → Real → Real) ec91734_3117_1_350 (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@Ring.toSemiring.{0} Real ec91734_3117_1_124))))) → @Mathlib.Meta.NormNum.IsInt.{0} Real ec91734_3117_1_124 a a' → @Mathlib.Meta.NormNum.IsInt.{0} Real ec91734_3117_1_124 b b' → @Eq.{1} Int (Int.add a' b') c → @Mathlib.Meta.NormNum.IsInt.{0} Real ec91734_3117_1_124 (ec91734_3117_1_350 a b) c :=
  @Mathlib.Meta.NormNum.isInt_add.{0} Real ec91734_3117_1_124 ec91734_3117_1_350

theorem ec91734_3117_1_428 :
    @Mathlib.Meta.NormNum.IsNat.{0} Real ec91734_3117_1_101 ec91734_3117_1_132 (nat_lit 0) :=
  @ec91734_3117_1_147 ec91734_3117_1_132 (nat_lit 0) (@Nat.cast_zero.{0} Real ec91734_3117_1_101)

theorem ec91734_3117_1_437 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@Nat.cast.{0} Real Real.instNatCast ec91734_3117_1_435) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) Bool.false ec91734_3117_1_435 (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat ec91734_3117_1_435

theorem ec91734_3117_1_445 :
    @Eq.{1} (Real → Real) ec91734_3117_1_420 ec91734_3117_1_420 :=
  @Eq.refl.{1} (Real → Real) ec91734_3117_1_420

@[reducible] noncomputable def ec91734_3117_1_463 :
    Real → Real :=
  ec91734_3117_1_325 ec91734_3117_1_313

theorem ec91734_3117_1_472 :
    ∀ (f : Real → Prop), @Eq.{1} Real ec91734_3117_1_308 ec91734_3117_1_308 → @Eq.{1} Prop (f ec91734_3117_1_308) (f ec91734_3117_1_308) :=
  @ec91734_3117_1_10 ec91734_3117_1_308 ec91734_3117_1_308

theorem ec91734_3117_1_474 :
    ∀ {b c₁ c₂ d : Real}, @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) ec91734_3117_1_313 b) c₁ → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) ec91734_3117_1_315 b) c₂ → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) c₁ c₂) d → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) ec91734_3117_1_313 ec91734_3117_1_315) b) d :=
  @ec91734_3117_1_52 ec91734_3117_1_313 ec91734_3117_1_315

theorem ec91734_3117_1_479 :
    ∀ {b c₁ c₂ d : Real}, @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) ec91734_3117_1_308 b) c₁ → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) ec91734_3117_1_315 b) c₂ → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) c₁ c₂) d → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) ec91734_3117_1_308 ec91734_3117_1_315) b) d :=
  @ec91734_3117_1_52 ec91734_3117_1_308 ec91734_3117_1_315

theorem ec91734_3117_1_481 :
    ∀ {a : Real} {a' b : Int}, @Eq.{1} (Real → Real) ec91734_3117_1_420 (@Neg.neg.{0} Real (@NegZeroClass.toNeg.{0} Real (@SubNegZeroMonoid.toNegZeroClass.{0} Real (@SubtractionMonoid.toSubNegZeroMonoid.{0} Real (@SubtractionCommMonoid.toSubtractionMonoid.{0} Real (@AddCommGroup.toDivisionAddCommMonoid.{0} Real (@Ring.toAddCommGroup.{0} Real ec91734_3117_1_124))))))) → @Mathlib.Meta.NormNum.IsInt.{0} Real ec91734_3117_1_124 a a' → @Eq.{1} Int (Int.neg a') b → @Mathlib.Meta.NormNum.IsInt.{0} Real ec91734_3117_1_124 (@Neg.neg.{0} Real (@NegZeroClass.toNeg.{0} Real (@SubNegZeroMonoid.toNegZeroClass.{0} Real (@SubtractionMonoid.toSubNegZeroMonoid.{0} Real (@SubtractionCommMonoid.toSubtractionMonoid.{0} Real (@AddCommGroup.toDivisionAddCommMonoid.{0} Real (@Ring.toAddCommGroup.{0} Real ec91734_3117_1_124)))))) a) b :=
  @Mathlib.Meta.NormNum.isInt_neg.{0} Real ec91734_3117_1_124 ec91734_3117_1_420

theorem ec91734_3117_1_487 :
    ∀ {e1 e2 t1 t2 : Real}, @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@Ring.toSemiring.{0} Real ec91734_3117_1_97)))) ec91734_3117_1_433 e1) t1 → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@Ring.toSemiring.{0} Real ec91734_3117_1_97)))) ec91734_3117_1_433 e2) t2 → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@Ring.toSemiring.{0} Real ec91734_3117_1_97)))) ec91734_3117_1_433 (@HSub.hSub.{0, 0, 0} Real Real Real (@instHSub.{0} Real (@SubNegMonoid.toSub.{0} Real (@AddGroup.toSubNegMonoid.{0} Real (@AddGroupWithOne.toAddGroup.{0} Real (@Ring.toAddGroupWithOne.{0} Real ec91734_3117_1_97))))) e1 e2)) (@HSub.hSub.{0, 0, 0} Real Real Real (@instHSub.{0} Real (@SubNegMonoid.toSub.{0} Real (@AddGroup.toSubNegMonoid.{0} Real (@AddGroupWithOne.toAddGroup.{0} Real (@Ring.toAddGroupWithOne.{0} Real ec91734_3117_1_97))))) t1 t2) :=
  @ec91734_3117_1_164 ec91734_3117_1_433

theorem ec91734_3117_1_508 :
    @Mathlib.Meta.NormNum.IsInt.{0} Real ec91734_3117_1_124 ec91734_3117_1_308 (Int.ofNat (nat_lit 1)) :=
  @ec91734_3117_1_185 ec91734_3117_1_308 (nat_lit 1) ec91734_3117_1_314

theorem ec91734_3117_1_509 :
    @Mathlib.Meta.NormNum.IsInt.{0} Real ec91734_3117_1_124 ec91734_3117_1_313 (Int.ofNat (nat_lit 10000)) :=
  @ec91734_3117_1_185 ec91734_3117_1_313 (nat_lit 10000) ec91734_3117_1_311

theorem ec91734_3117_1_515 :
    @Mathlib.Meta.NormNum.IsNat.{0} Real ec91734_3117_1_101 ec91734_3117_1_411 (nat_lit 1) :=
  @ec91734_3117_1_147 ec91734_3117_1_411 (nat_lit 1) ec91734_3117_1_154

@[reducible] noncomputable def ec91734_3117_1_531 :
    Real :=
  @Inv.inv.{0} Real (@InvOneClass.toInv.{0} Real ec91734_3117_1_346) ec91734_3117_1_409

@[reducible] noncomputable def ec91734_3117_1_534 :
    Real → Real :=
  ec91734_3117_1_384 ec91734_3117_1_415

@[reducible] noncomputable def ec91734_3117_1_536 :
    Real :=
  ec91734_3117_1_458 ec91734_3117_1_315

@[reducible] noncomputable def ec91734_3117_1_539 :
    Real :=
  ec91734_3117_1_468 ec91734_3117_1_315

theorem ec91734_3117_1_541 :
    ∀ (b₁ : Real) (b₂ : Nat), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) ec91734_3117_1_313 ec91734_3117_1_308) ec91734_3117_1_313 → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) ec91734_3117_1_313 (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) b₁ b₂) ec91734_3117_1_308)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) b₁ b₂) ec91734_3117_1_313) :=
  @ec91734_3117_1_364 ec91734_3117_1_308 ec91734_3117_1_313

theorem ec91734_3117_1_543 :
    ∀ (b₁ : Real) (b₂ : Nat), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) ec91734_3117_1_308 ec91734_3117_1_308) ec91734_3117_1_308 → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) ec91734_3117_1_308 (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) b₁ b₂) ec91734_3117_1_308)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) b₁ b₂) ec91734_3117_1_308) :=
  @ec91734_3117_1_30 ec91734_3117_1_308 ec91734_3117_1_308 ec91734_3117_1_308

@[reducible] noncomputable def ec91734_3117_1_544 :
    Real → Real :=
  ec91734_3117_1_418 ec91734_3117_1_411

theorem ec91734_3117_1_550 :
    @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) ec91734_3117_1_539) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) :=
  ec91734_3117_1_38 ec91734_3117_1_539

theorem ec91734_3117_1_551 :
    @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) ec91734_3117_1_536 (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) ec91734_3117_1_536 :=
  ec91734_3117_1_11 ec91734_3117_1_536

theorem ec91734_3117_1_553 :
    @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) ec91734_3117_1_539 (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) ec91734_3117_1_539 :=
  ec91734_3117_1_11 ec91734_3117_1_539

theorem ec91734_3117_1_556 :
    @Eq.{1} Real ec91734_3117_1_308 ec91734_3117_1_308 :=
  @Eq.symm.{1} Real ec91734_3117_1_308 ec91734_3117_1_308 (@rfl.{1} Real ec91734_3117_1_308)

@[reducible] noncomputable def ec91734_3117_1_568 :
    Real → Real :=
  ec91734_3117_1_418 ec91734_3117_1_433

theorem ec91734_3117_1_573 :
    @Mathlib.Meta.NormNum.IsNat.{0} Real ec91734_3117_1_101 ec91734_3117_1_409 (nat_lit 10000) :=
  @ec91734_3117_1_147 ec91734_3117_1_409 (nat_lit 10000) ec91734_3117_1_389

theorem ec91734_3117_1_593 :
    @Mathlib.Meta.NormNum.IsNat.{0} Real ec91734_3117_1_101 ec91734_3117_1_433 (nat_lit 10000) :=
  @ec91734_3117_1_147 ec91734_3117_1_433 (nat_lit 10000) ec91734_3117_1_389

theorem ec91734_3117_1_611 :
    @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec91734_3117_1_466) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 1000000) (nat_lit 1)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.liftUnit Bool.false ec91734_3117_1_466 Bool.false (nat_lit 1000000) (nat_lit 1) ec91734_3117_1_437

@[reducible] noncomputable def ec91734_3117_1_618 :
    Real :=
  ec91734_3117_1_67 (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real (@DivisionRing.toDivInvMonoid.{0} Real ec91734_3117_1_51))) ec91734_3117_1_433 ec91734_3117_1_409

theorem ec91734_3117_1_650 :
    @Eq.{1} Real ec91734_3117_1_411 (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@Nat.rawCast.{0} Real (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} Real (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Real (@Semiring.toNonAssocSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (nat_lit 1)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) :=
  @ec91734_3117_1_18 ec91734_3117_1_411 (nat_lit 1) ec91734_3117_1_515

theorem ec91734_3117_1_666 :
    ∀ {b b' c : Real}, @Eq.{1} Real ec91734_3117_1_411 ec91734_3117_1_539 → @Eq.{1} Real b b' → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) ec91734_3117_1_539 b') c → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) ec91734_3117_1_411 b) c :=
  @ec91734_3117_1_34 ec91734_3117_1_411 ec91734_3117_1_539

theorem ec91734_3117_1_678 :
    ∀ {b b' c : Real}, @Eq.{1} Real ec91734_3117_1_433 ec91734_3117_1_536 → @Eq.{1} Real b b' → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) ec91734_3117_1_536 b') c → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) ec91734_3117_1_433 b) c :=
  @ec91734_3117_1_34 ec91734_3117_1_433 ec91734_3117_1_536

theorem ec91734_3117_1_726 :
    @Eq.{1} Real ec91734_3117_1_433 (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@Nat.rawCast.{0} Real (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} Real (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Real (@Semiring.toNonAssocSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (nat_lit 10000)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) :=
  @ec91734_3117_1_18 ec91734_3117_1_433 (nat_lit 10000) ec91734_3117_1_593

theorem ec91734_3117_1_826 :
    @LT.lt.{0} Real (@Preorder.toLT.{0} Real (@PartialOrder.toPreorder.{0} Real Real.partialOrder)) ec91734_3117_1_132 ec91734_3117_1_409 :=
  @Mathlib.Meta.NormNum.isNat_lt_true.{0} Real Real.semiring Real.partialOrder Real.instIsOrderedRing (@FloorSemiring.instCharZero.{0} Real ec91734_3117_1_44 Real.partialOrder ec91734_3117_1_106) ec91734_3117_1_132 ec91734_3117_1_409 (nat_lit 0) (nat_lit 10000) ec91734_3117_1_428 ec91734_3117_1_573 (@Eq.refl.{1} Bool Bool.false)

theorem ec91734_3117_1_861 :
    @Eq.{1} Real (ec91734_3117_1_463 ec91734_3117_1_308) (@Nat.rawCast.{0} Real ec91734_3117_1_241 (nat_lit 10000)) :=
  @Mathlib.Meta.NormNum.IsNat.to_raw_eq.{0} Real (ec91734_3117_1_463 ec91734_3117_1_308) (nat_lit 10000) ec91734_3117_1_241 (@ec91734_3117_1_400 ec91734_3117_1_313 ec91734_3117_1_308 (nat_lit 10000) (nat_lit 1) (nat_lit 10000) ec91734_3117_1_390 ec91734_3117_1_311 ec91734_3117_1_314 ec91734_3117_1_48)

theorem ec91734_3117_1_863 :
    @Eq.{1} Real (ec91734_3117_1_325 ec91734_3117_1_308 ec91734_3117_1_308) (@Nat.rawCast.{0} Real ec91734_3117_1_241 (nat_lit 1)) :=
  @Mathlib.Meta.NormNum.IsNat.to_raw_eq.{0} Real (ec91734_3117_1_325 ec91734_3117_1_308 ec91734_3117_1_308) (nat_lit 1) ec91734_3117_1_241 (@ec91734_3117_1_400 ec91734_3117_1_308 ec91734_3117_1_308 (nat_lit 1) (nat_lit 1) (nat_lit 1) ec91734_3117_1_390 ec91734_3117_1_314 ec91734_3117_1_314 (@Eq.refl.{1} Nat (nat_lit 1)))

theorem ec91734_3117_1_875 :
    @Eq.{1} Real (ec91734_3117_1_420 ec91734_3117_1_308) (@Int.rawCast.{0} Real ec91734_3117_1_124 (Int.negOfNat (nat_lit 1))) :=
  @Mathlib.Meta.NormNum.IsInt.to_raw_eq.{0} Real (ec91734_3117_1_420 ec91734_3117_1_308) (Int.negOfNat (nat_lit 1)) ec91734_3117_1_124 (@ec91734_3117_1_481 ec91734_3117_1_308 (Int.ofNat (nat_lit 1)) (Int.negOfNat (nat_lit 1)) ec91734_3117_1_445 ec91734_3117_1_508 (@Eq.refl.{1} Int (Int.negOfNat (nat_lit 1))))

theorem ec91734_3117_1_889 :
    @Mathlib.Meta.NormNum.IsNat.{0} Real (@AddGroupWithOne.toAddMonoidWithOne.{0} Real (@Ring.toAddGroupWithOne.{0} Real ec91734_3117_1_124)) (ec91734_3117_1_444 ec91734_3117_1_313) (nat_lit 0) :=
  @ec91734_3117_1_170 (ec91734_3117_1_444 ec91734_3117_1_313) (nat_lit 0) (@ec91734_3117_1_427 ec91734_3117_1_250 ec91734_3117_1_313 (Int.negOfNat (nat_lit 10000)) (Int.ofNat (nat_lit 10000)) (Int.ofNat (nat_lit 0)) ec91734_3117_1_383 ec91734_3117_1_246 ec91734_3117_1_509 ec91734_3117_1_68)

theorem ec91734_3117_1_914 :
    @Eq.{1} Real (ec91734_3117_1_463 ec91734_3117_1_244) (@Int.rawCast.{0} Real ec91734_3117_1_124 (Int.negOfNat (nat_lit 10000))) :=
  @Mathlib.Meta.NormNum.IsInt.to_raw_eq.{0} Real (ec91734_3117_1_463 ec91734_3117_1_244) (Int.negOfNat (nat_lit 10000)) ec91734_3117_1_124 (@Mathlib.Meta.NormNum.isInt_mul.{0} Real ec91734_3117_1_124 ec91734_3117_1_399 ec91734_3117_1_313 ec91734_3117_1_244 (Int.ofNat (nat_lit 10000)) (Int.negOfNat (nat_lit 1)) (Int.negOfNat (nat_lit 10000)) (ec91734_3117_1_65 ec91734_3117_1_399) ec91734_3117_1_509 ec91734_3117_1_251 ec91734_3117_1_71)

end Range

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_TranslationPath
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Central translation of the padding list

Expand from a small box to a scale where the target translation can
be realized by matching. Return along the translated boxes. The
connections to the padding list then give simultaneous central
translations respecting the helper congruences. All channels use
the same list, independent of the values to be translated.
-/

noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport

open Real

theorem ec86419_1889_1_45 :
    ∀ {a b c d : Real}, @Eq.{1} Real (@Inv.inv.{0} Real (@InvOneClass.toInv.{0} Real (@DivInvOneMonoid.toInvOneClass.{0} Real (@DivisionMonoid.toDivInvOneMonoid.{0} Real (@DivisionCommMonoid.toDivisionMonoid.{0} Real (@CommGroupWithZero.toDivisionCommMonoid.{0} Real (@Semifield.toCommGroupWithZero.{0} Real ec86419_1889_1_25)))))) b) c → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real (@Semifield.toCommSemiring.{0} Real ec86419_1889_1_25))))) a c) d → @Eq.{1} Real (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real (@GroupWithZero.toDivInvMonoid.{0} Real (@DivisionSemiring.toGroupWithZero.{0} Real (@Semifield.toDivisionSemiring.{0} Real ec86419_1889_1_25))))) a b) d :=
  @Mathlib.Tactic.Ring.Common.div_pf.{0} Real ec86419_1889_1_25

theorem ec86419_1889_1_49 :
    ∀ {a a' b b' c : Real}, @Eq.{1} Real a a' → @Eq.{1} Real b b' → @Eq.{1} Real (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real (@GroupWithZero.toDivInvMonoid.{0} Real (@DivisionSemiring.toGroupWithZero.{0} Real (@Semifield.toDivisionSemiring.{0} Real ec86419_1889_1_25))))) a' b') c → @Eq.{1} Real (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real (@GroupWithZero.toDivInvMonoid.{0} Real (@DivisionSemiring.toGroupWithZero.{0} Real (@Semifield.toDivisionSemiring.{0} Real ec86419_1889_1_25))))) a b) c :=
  @Mathlib.Tactic.Ring.Common.div_congr.{0} Real ec86419_1889_1_25

@[reducible] noncomputable def ec86419_1889_1_51 :
    DivisionSemiring.{0} Real :=
  @Semifield.toDivisionSemiring.{0} Real ec86419_1889_1_25

@[reducible] noncomputable def ec86419_1889_1_65 :
    Semiring.{0} Real :=
  @DivisionSemiring.toSemiring.{0} Real ec86419_1889_1_51

@[reducible] noncomputable def ec86419_1889_1_72 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec86419_1889_1_57

@[reducible] noncomputable def ec86419_1889_1_73 :
    AddMonoidWithOne.{0} Real :=
  @Mathlib.Meta.NormNum.instAddMonoidWithOne'.{0} Real ec86419_1889_1_65

theorem ec86419_1889_1_88 :
    ∀ (n : Nat), @Mathlib.Meta.NormNum.IsNat.{0} Real ec86419_1889_1_81 (@Nat.rawCast.{0} Real ec86419_1889_1_81 n) n :=
  @Mathlib.Meta.NormNum.IsNat.of_raw.{0} Real ec86419_1889_1_81

theorem ec86419_1889_1_92 :
    @Mathlib.Meta.NormNum.IsNat.{0} Real ec86419_1889_1_81 (@Nat.rawCast.{0} Real ec86419_1889_1_81 (nat_lit 10)) (nat_lit 10) :=
  ec86419_1889_1_88 (nat_lit 10)

theorem ec86419_1889_1_96 :
    @Mathlib.Meta.NormNum.IsNat.{0} Real ec86419_1889_1_81 (@Nat.rawCast.{0} Real ec86419_1889_1_81 (nat_lit 1)) (nat_lit 1) :=
  ec86419_1889_1_88 (nat_lit 1)

@[reducible] noncomputable def ec86419_1889_1_97 :
    Real :=
  ec86419_1889_1_87 (nat_lit 2)

@[reducible] noncomputable def ec86419_1889_1_98 :
    Real :=
  @Nat.rawCast.{0} Real ec86419_1889_1_73 (nat_lit 1)

theorem ec86419_1889_1_102 :
    @Eq.{1} Nat ec86419_1889_1_90 ec86419_1889_1_90 :=
  @rfl.{1} Nat ec86419_1889_1_90

theorem ec86419_1889_1_105 :
    ∀ {b₃ c : Real} (b₁ : Real) (b₂ : Nat), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) ec86419_1889_1_97 b₃) c → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) ec86419_1889_1_97 (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) b₁ b₂) b₃)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) b₁ b₂) c) :=
  @ec86419_1889_1_7 ec86419_1889_1_97

theorem ec86419_1889_1_108 :
    @Eq.{1} (Real → Real → Real) ec86419_1889_1_100 ec86419_1889_1_100 :=
  @Eq.refl.{1} (Real → Real → Real) ec86419_1889_1_100

theorem ec86419_1889_1_110 :
    ∀ {a b : Real} {a' b' c : Nat}, @Eq.{1} (Real → Real → Real) ec86419_1889_1_100 (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real ec86419_1889_1_18)))) → @Mathlib.Meta.NormNum.IsNat.{0} Real (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} Real (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Real (@Semiring.toNonAssocSemiring.{0} Real ec86419_1889_1_18))) a a' → @Mathlib.Meta.NormNum.IsNat.{0} Real (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} Real (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Real (@Semiring.toNonAssocSemiring.{0} Real ec86419_1889_1_18))) b b' → @Eq.{1} Nat (Nat.mul a' b') c → @Mathlib.Meta.NormNum.IsNat.{0} Real (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} Real (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Real (@Semiring.toNonAssocSemiring.{0} Real ec86419_1889_1_18))) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real ec86419_1889_1_18))) a b) c :=
  @Mathlib.Meta.NormNum.isNat_mul.{0} Real ec86419_1889_1_18 ec86419_1889_1_100

theorem ec86419_1889_1_131 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@Nat.cast.{0} Real Real.instNatCast ec86419_1889_1_128) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) Bool.false ec86419_1889_1_128 (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat ec86419_1889_1_128

theorem ec86419_1889_1_134 :
    ∀ (f : Real → Prop), @Eq.{1} Real ec86419_1889_1_94 ec86419_1889_1_94 → @Eq.{1} Prop (f ec86419_1889_1_94) (f ec86419_1889_1_94) :=
  @congrArg.{1, 1} Real Prop ec86419_1889_1_94 ec86419_1889_1_94

@[reducible] noncomputable def ec86419_1889_1_143 :
    Real :=
  @Inv.inv.{0} Real (@InvOneClass.toInv.{0} Real (@DivInvOneMonoid.toInvOneClass.{0} Real (@DivisionMonoid.toDivInvOneMonoid.{0} Real (@GroupWithZero.toDivisionMonoid.{0} Real (@DivisionSemiring.toGroupWithZero.{0} Real ec86419_1889_1_51))))) ec86419_1889_1_94

theorem ec86419_1889_1_157 :
    ∀ (b₁ : Real) (b₂ : Nat), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) ec86419_1889_1_93 ec86419_1889_1_94) ec86419_1889_1_93 → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) ec86419_1889_1_93 (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) b₁ b₂) ec86419_1889_1_94)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) b₁ b₂) ec86419_1889_1_93) :=
  @ec86419_1889_1_7 ec86419_1889_1_93 ec86419_1889_1_94 ec86419_1889_1_93

theorem ec86419_1889_1_160 :
    ∀ (b₁ : Real) (b₂ : Nat), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) ec86419_1889_1_95 ec86419_1889_1_94) ec86419_1889_1_95 → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) ec86419_1889_1_95 (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) b₁ b₂) ec86419_1889_1_94)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) b₁ b₂) ec86419_1889_1_95) :=
  @ec86419_1889_1_7 ec86419_1889_1_95 ec86419_1889_1_94 ec86419_1889_1_95

theorem ec86419_1889_1_162 :
    @Eq.{1} Real ec86419_1889_1_94 ec86419_1889_1_94 :=
  @Eq.symm.{1} Real ec86419_1889_1_94 ec86419_1889_1_94 (@rfl.{1} Real ec86419_1889_1_94)

theorem ec86419_1889_1_292 :
    @Eq.{1} Real (ec86419_1889_1_100 ec86419_1889_1_95 ec86419_1889_1_94) (@Nat.rawCast.{0} Real ec86419_1889_1_81 (nat_lit 10)) :=
  @Mathlib.Meta.NormNum.IsNat.to_raw_eq.{0} Real (ec86419_1889_1_100 ec86419_1889_1_95 ec86419_1889_1_94) (nat_lit 10) ec86419_1889_1_81 (@ec86419_1889_1_110 ec86419_1889_1_95 ec86419_1889_1_94 (nat_lit 10) (nat_lit 1) (nat_lit 10) ec86419_1889_1_108 ec86419_1889_1_92 ec86419_1889_1_96 (@Eq.refl.{1} Nat (nat_lit 10)))

theorem ec86419_1889_1_293 :
    @Eq.{1} Real (ec86419_1889_1_100 ec86419_1889_1_93 ec86419_1889_1_94) (@Nat.rawCast.{0} Real ec86419_1889_1_81 (nat_lit 20)) :=
  @Mathlib.Meta.NormNum.IsNat.to_raw_eq.{0} Real (ec86419_1889_1_100 ec86419_1889_1_93 ec86419_1889_1_94) (nat_lit 20) ec86419_1889_1_81 (@ec86419_1889_1_110 ec86419_1889_1_93 ec86419_1889_1_94 (nat_lit 20) (nat_lit 1) (nat_lit 20) ec86419_1889_1_108 (ec86419_1889_1_88 (nat_lit 20)) ec86419_1889_1_96 ec86419_1889_1_6)

variable {L v : ℝ}
  {e : ℕ}

@[reducible] noncomputable def ec86419_2359_1_177 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 193545) ec86419_2359_1_114

@[reducible] noncomputable def ec86419_2359_1_178 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec86419_2359_1_114

@[reducible] noncomputable def ec86419_2359_1_182 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 61479) ec86419_2359_1_114

@[reducible] noncomputable def ec86419_2359_1_185 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 206150144) ec86419_2359_1_114

@[reducible] noncomputable def ec86419_2359_1_186 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 7) ec86419_2359_1_114

@[reducible] noncomputable def ec86419_2359_1_188 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 20493) ec86419_2359_1_114

@[reducible] noncomputable def ec86419_2359_1_194 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec86419_2359_1_114

@[reducible] noncomputable def ec86419_2359_1_196 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18446744073709551616) ec86419_2359_1_114

@[reducible] noncomputable def ec86419_2359_1_203 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3519) ec86419_2359_1_114

@[reducible] noncomputable def ec86419_2359_1_210 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 197141504) ec86419_2359_1_114

@[reducible] noncomputable def ec86419_2359_1_213 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec86419_2359_1_114

@[reducible] noncomputable def ec86419_2359_1_214 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 404685) ec86419_2359_1_114

@[reducible] noncomputable def ec86419_2359_1_217 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 263925) ec86419_2359_1_114

@[reducible] noncomputable def ec86419_2359_1_222 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1319401) ec86419_2359_1_114

@[reducible] noncomputable def ec86419_2359_1_224 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1345823744) ec86419_2359_1_114

@[reducible] noncomputable def ec86419_2359_1_255 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec86419_2359_1_185

@[reducible] noncomputable def ec86419_2359_1_289 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec86419_2359_1_186

@[reducible] noncomputable def ec86419_2359_1_302 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec86419_2359_1_224

@[reducible] noncomputable def ec86419_2359_1_308 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec86419_2359_1_210

theorem ec86419_2359_1_416 :
    @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 1000000) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 15625) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.false (nat_lit 1000000) (nat_lit 6) (nat_lit 2) (nat_lit 15625) (@Eq.refl.{1} Bool Bool.true) (@Eq.refl.{1} Bool Bool.true)

theorem ec86419_2359_1_597 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@Nat.cast.{0} Real Real.instNatCast ec86419_2359_1_594) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) Bool.false ec86419_2359_1_594 (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat ec86419_2359_1_594

theorem ec86419_2359_1_951 :
    @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec86419_2359_1_656) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 1000000) (nat_lit 1)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.liftUnit Bool.false ec86419_2359_1_656 Bool.false (nat_lit 1000000) (nat_lit 1) ec86419_2359_1_597

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_NetworkExistence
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

open Real Filter

/-! ## Three scales besides those internal to `CentralTransport` -/

theorem ec53021_1634_1_75 :
    ∀ (b : Real), Not (@LT.lt.{0} Real Real.instLT ec53021_1634_1_51 b) → @LE.le.{0} Real Real.instLE b ec53021_1634_1_51 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLt ec53021_1634_1_51

@[reducible] noncomputable def ec53021_1634_1_78 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec53021_1634_1_48

@[reducible] noncomputable def ec53021_1634_1_79 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000000000) ec53021_1634_1_48

theorem ec53021_1634_1_147 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@Nat.cast.{0} Real Real.instNatCast ec53021_1634_1_140) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) Bool.false ec53021_1634_1_140 (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat ec53021_1634_1_140

@[reducible] noncomputable def ec53021_2221_1_42 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec53021_2221_1_30

@[reducible] noncomputable def ec53021_2221_1_44 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec53021_2221_1_30

theorem ec53021_2221_1_96 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@Nat.cast.{0} Real Real.instNatCast ec53021_2221_1_91) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) Bool.false ec53021_2221_1_91 (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat ec53021_2221_1_91

theorem ec53021_2381_1_78 :
    @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 10000000000) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 2) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 9765625) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.true (nat_lit 10000000000) (nat_lit 10) (nat_lit 2) (nat_lit 9765625) (@Eq.refl.{1} Bool Bool.true) (@Eq.refl.{1} Bool Bool.true)

theorem ec53021_2381_1_79 :
    @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 1000) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 2) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 125) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.true (nat_lit 1000) (nat_lit 3) (nat_lit 2) (nat_lit 125) (@Eq.refl.{1} Bool Bool.true) (@Eq.refl.{1} Bool Bool.true)

variable {P}

namespace Plan

@[reducible] noncomputable def ec53021_2689_1_29 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec53021_2689_1_21

theorem ec53021_2689_1_53 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@Nat.cast.{0} Real Real.instNatCast ec53021_2689_1_51) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) Bool.false ec53021_2689_1_51 (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat ec53021_2689_1_51

theorem ec53021_2924_1_68 :
    @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 1000000) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 2) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 15625) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.true (nat_lit 1000000) (nat_lit 6) (nat_lit 2) (nat_lit 15625) (@Eq.refl.{1} Bool Bool.true) (@Eq.refl.{1} Bool Bool.true)

theorem ec53021_2924_1_107 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@Nat.cast.{0} Real Real.instNatCast ec53021_2924_1_103) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) Bool.false ec53021_2924_1_103 (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat ec53021_2924_1_103

theorem ec53021_2924_1_194 :
    @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true ec53021_2924_1_111) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 1000000) (nat_lit 1)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.liftUnit Bool.true ec53021_2924_1_111 Bool.false (nat_lit 1000000) (nat_lit 1) ec53021_2924_1_107

@[reducible] noncomputable def ec53021_3195_1_173 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 20493) ec53021_3195_1_113

@[reducible] noncomputable def ec53021_3195_1_177 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3519) ec53021_3195_1_113

@[reducible] noncomputable def ec53021_3195_1_186 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 87975) ec53021_3195_1_113

@[reducible] noncomputable def ec53021_3195_1_187 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 8860928) ec53021_3195_1_113

@[reducible] noncomputable def ec53021_3195_1_188 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec53021_3195_1_113

@[reducible] noncomputable def ec53021_3195_1_192 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18446744073709551616) ec53021_3195_1_113

@[reducible] noncomputable def ec53021_3195_1_193 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 38709) ec53021_3195_1_113

@[reducible] noncomputable def ec53021_3195_1_194 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 61479) ec53021_3195_1_113

@[reducible] noncomputable def ec53021_3195_1_196 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 742509) ec53021_3195_1_113

@[reducible] noncomputable def ec53021_3195_1_198 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec53021_3195_1_113

@[reducible] noncomputable def ec53021_3195_1_199 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec53021_3195_1_113

@[reducible] noncomputable def ec53021_3195_1_201 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 7) ec53021_3195_1_113

@[reducible] noncomputable def ec53021_3195_1_206 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 189033728) ec53021_3195_1_113

@[reducible] noncomputable def ec53021_3195_1_210 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec53021_3195_1_206

@[reducible] noncomputable def ec53021_3195_1_252 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec53021_3195_1_187

theorem ec53021_3195_1_379 :
    @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 1000000) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 15625) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.false (nat_lit 1000000) (nat_lit 6) (nat_lit 2) (nat_lit 15625) (@Eq.refl.{1} Bool Bool.true) (@Eq.refl.{1} Bool Bool.true)

theorem ec53021_3195_1_581 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@Nat.cast.{0} Real Real.instNatCast ec53021_3195_1_561) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) Bool.false ec53021_3195_1_561 (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat ec53021_3195_1_561

theorem ec53021_3195_1_1035 :
    @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec53021_3195_1_631) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 1000000) (nat_lit 1)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.liftUnit Bool.false ec53021_3195_1_631 Bool.false (nat_lit 1000000) (nat_lit 1) ec53021_3195_1_581

@[reducible] noncomputable def ec53021_3397_1_87 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 20493) ec53021_3397_1_57

@[reducible] noncomputable def ec53021_3397_1_91 :
    Real :=
  ec53021_3397_1_17 ec53021_3397_1_34

@[reducible] noncomputable def ec53021_3397_1_92 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 7) ec53021_3397_1_57

@[reducible] noncomputable def ec53021_3397_1_96 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec53021_3397_1_57

@[reducible] noncomputable def ec53021_3397_1_98 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3519) ec53021_3397_1_57

@[reducible] noncomputable def ec53021_3397_1_99 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec53021_3397_1_57

@[reducible] noncomputable def ec53021_3397_1_102 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18446744073709551616) ec53021_3397_1_57

@[reducible] noncomputable def ec53021_3397_1_104 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 263925) ec53021_3397_1_57

@[reducible] noncomputable def ec53021_3397_1_106 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec53021_3397_1_57

@[reducible] noncomputable def ec53021_3397_1_107 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 61479) ec53021_3397_1_57

theorem ec53021_3397_1_178 :
    @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 1000000) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 15625) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.false (nat_lit 1000000) (nat_lit 6) (nat_lit 2) (nat_lit 15625) (@Eq.refl.{1} Bool Bool.true) (@Eq.refl.{1} Bool Bool.true)

theorem ec53021_3397_1_269 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@Nat.cast.{0} Real Real.instNatCast ec53021_3397_1_260) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) Bool.false ec53021_3397_1_260 (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat ec53021_3397_1_260

theorem ec53021_3397_1_423 :
    @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec53021_3397_1_279) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 1000000) (nat_lit 1)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.liftUnit Bool.false ec53021_3397_1_279 Bool.false (nat_lit 1000000) (nat_lit 1) ec53021_3397_1_269

@[reducible] noncomputable def ec53021_3611_1_111 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 7) ec53021_3611_1_69

@[reducible] noncomputable def ec53021_3611_1_112 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec53021_3611_1_69

@[reducible] noncomputable def ec53021_3611_1_117 :
    Real :=
  ec53021_3611_1_0 ec53021_3611_1_44

@[reducible] noncomputable def ec53021_3611_1_118 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 20493) ec53021_3611_1_69

@[reducible] noncomputable def ec53021_3611_1_119 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec53021_3611_1_69

@[reducible] noncomputable def ec53021_3611_1_120 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3519) ec53021_3611_1_69

@[reducible] noncomputable def ec53021_3611_1_121 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18446744073709551616) ec53021_3611_1_69

@[reducible] noncomputable def ec53021_3611_1_123 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 61479) ec53021_3611_1_69

@[reducible] noncomputable def ec53021_3611_1_125 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 263925) ec53021_3611_1_69

theorem ec53021_3611_1_207 :
    @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 1000000) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 15625) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.false (nat_lit 1000000) (nat_lit 6) (nat_lit 2) (nat_lit 15625) (@Eq.refl.{1} Bool Bool.true) (@Eq.refl.{1} Bool Bool.true)

theorem ec53021_3611_1_310 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@Nat.cast.{0} Real Real.instNatCast ec53021_3611_1_297) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) Bool.false ec53021_3611_1_297 (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat ec53021_3611_1_297

theorem ec53021_3611_1_528 :
    @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec53021_3611_1_314) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 1000000) (nat_lit 1)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.liftUnit Bool.false ec53021_3611_1_314 Bool.false (nat_lit 1000000) (nat_lit 1) ec53021_3611_1_310

end Plan

/-! ## Assembling on common lists -/

/-! ## Invoking the construction at sufficiently large q -/

theorem ec53021_7088_1_56 :
    ∀ {s t : Set.{0} Nat}, @Membership.mem.{0, 0} (Set.{0} Nat) (Filter.{0} Nat) (@Filter.instMembership.{0} Nat) ec53021_7088_1_7 s → @Membership.mem.{0, 0} (Set.{0} Nat) (Filter.{0} Nat) (@Filter.instMembership.{0} Nat) ec53021_7088_1_7 (@Set.ofPred.{0} Nat fun (x : Nat) ↦ @Membership.mem.{0, 0} Nat (Set.{0} Nat) (@Set.instMembership.{0} Nat) s x → @Membership.mem.{0, 0} Nat (Set.{0} Nat) (@Set.instMembership.{0} Nat) t x) → @Membership.mem.{0, 0} (Set.{0} Nat) (Filter.{0} Nat) (@Filter.instMembership.{0} Nat) ec53021_7088_1_7 t :=
  @Filter.mp_mem.{0} Nat ec53021_7088_1_7

theorem ec53021_7088_1_98 :
    ∀ (b : Real), Not (@LT.lt.{0} Real Real.instLT ec53021_7088_1_69 b) → @LE.le.{0} Real Real.instLE b ec53021_7088_1_69 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLt ec53021_7088_1_69

@[reducible] noncomputable def ec53021_7088_1_99 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 297) ec53021_7088_1_67

@[reducible] noncomputable def ec53021_7088_1_102 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec53021_7088_1_67

@[reducible] noncomputable def ec53021_7088_1_108 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2125) ec53021_7088_1_67

@[reducible] noncomputable def ec53021_7088_1_115 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1485) ec53021_7088_1_67

@[reducible] noncomputable def ec53021_7088_1_157 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec53021_7088_1_102

theorem ec53021_7088_1_159 :
    ∀ (b c : Real), @LT.lt.{0} Real Real.instLT ec53021_7088_1_157 b → @LE.le.{0} Real Real.instLE b c → @LT.lt.{0} Real Real.instLT ec53021_7088_1_157 c :=
  OAI.NumberTheory.Transcendence.Arith.Scl.chainSW ec53021_7088_1_157

theorem ec53021_7088_1_202 :
    @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 10000000000) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 2) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 9765625) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.true (nat_lit 10000000000) (nat_lit 10) (nat_lit 2) (nat_lit 9765625) (@Eq.refl.{1} Bool Bool.true) (@Eq.refl.{1} Bool Bool.true)

@[reducible] noncomputable def ec53021_7088_1_211 :
    Nat → Nat → Nat :=
  ec53021_7088_1_30 (@instHMul.{0} Nat (@MulOne.toMul.{0} Nat (@MulOneClass.toMulOne.{0} Nat (@Monoid.toMulOneClass.{0} Nat Nat.instMonoid))))

@[reducible] noncomputable def ec53021_7088_1_354 :
    Real :=
  ec53021_7088_1_240 ec53021_7088_1_258

@[reducible] noncomputable def ec53021_7088_1_372 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true ec53021_7088_1_359

theorem ec53021_7088_1_376 :
    ∀ (c : Real), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53021_7088_1_363 → @LE.le.{0} Real Real.instLE ec53021_7088_1_363 c → @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero c :=
  OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53021_7088_1_363

theorem ec53021_7088_1_416 :
    ∀ (c : Real), @LE.le.{0} Real Real.instLE ec53021_7088_1_157 ec53021_7088_1_372 → @LT.lt.{0} Real Real.instLT ec53021_7088_1_372 c → @LT.lt.{0} Real Real.instLT ec53021_7088_1_157 c :=
  OAI.NumberTheory.Transcendence.Arith.Scl.chainWS ec53021_7088_1_157 ec53021_7088_1_372

@[reducible] noncomputable def ec53021_7088_1_810 :
    Nat → Nat → Nat :=
  fun (e₁ q : Nat) ↦ ec53021_7088_1_201 q e₁

@[reducible] noncomputable def ec53021_7088_1_812 :
    Nat → Nat → Nat :=
  fun (e₂ q : Nat) ↦ ec53021_7088_1_201 q e₂

@[reducible] noncomputable def ec53021_7088_1_815 :
    Nat → Real → Real :=
  fun (q : Nat) ↦ ec53021_7088_1_95 (ec53021_7088_1_9 q)

@[reducible] noncomputable def ec53021_7088_1_816 :
    Nat → Nat → Nat :=
  fun (e₃ q : Nat) ↦ ec53021_7088_1_201 q e₃

@[reducible] noncomputable def ec53021_7088_1_822 :
    Nat → Nat → Nat → Nat :=
  fun (e₁ e₂ q : Nat) ↦ ec53021_7088_1_211 (ec53021_7088_1_810 e₁ q) (ec53021_7088_1_812 e₂ q)

@[reducible] noncomputable def ec53021_7088_1_827 :
    Nat → Nat → Nat → Nat → Nat :=
  fun (e₁ e₂ e₃ q : Nat) ↦ ec53021_7088_1_211 (ec53021_7088_1_822 e₁ e₂ q) (ec53021_7088_1_816 e₃ q)

@[reducible] noncomputable def ec53021_7088_1_831 :
    Nat → Nat → Nat :=
  fun (e₁ q : Nat) ↦ ec53021_7088_1_810 e₁ q

@[reducible] noncomputable def ec53021_7088_1_832 :
    Nat → Nat → Nat :=
  fun (e₂ q : Nat) ↦ ec53021_7088_1_812 e₂ q

@[reducible] noncomputable def ec53021_7088_1_836 :
    Nat → Nat → Nat → Nat :=
  fun (e₁ e₂ q : Nat) ↦ ec53021_7088_1_822 e₁ e₂ q

@[reducible] noncomputable def ec53021_7088_1_837 :
    Nat → Nat → Nat → Nat → Nat :=
  fun (e₁ e₂ e₃ q : Nat) ↦ ec53021_7088_1_827 e₁ e₂ e₃ q

@[reducible] noncomputable def ec53021_7088_1_847 :
    Nat → Nat → Nat :=
  fun (e₂ q : Nat) ↦ ec53021_7088_1_832 e₂ q

@[reducible] noncomputable def ec53021_7088_1_848 :
    Nat → Nat → Nat :=
  fun (e₁ q : Nat) ↦ ec53021_7088_1_831 e₁ q

@[reducible] noncomputable def ec53021_7088_1_851 :
    Nat → Nat → Nat → Nat :=
  fun (e₁ e₂ q : Nat) ↦ ec53021_7088_1_836 e₁ e₂ q

@[reducible] noncomputable def ec53021_7088_1_852 :
    Nat → Nat → Nat → Nat → Nat :=
  fun (e₁ e₂ e₃ q : Nat) ↦ ec53021_7088_1_837 e₁ e₂ e₃ q

@[reducible] noncomputable def ec53021_7088_1_860 :
    Nat → Nat → Nat :=
  fun (e₂ q : Nat) ↦ ec53021_7088_1_847 e₂ q

@[reducible] noncomputable def ec53021_7088_1_861 :
    Nat → Nat → Nat → Nat :=
  fun (e₁ e₂ q : Nat) ↦ ec53021_7088_1_851 e₁ e₂ q

@[reducible] noncomputable def ec53021_7088_1_863 :
    Nat → Nat → Nat → Nat → Nat :=
  fun (e₁ e₂ e₃ q : Nat) ↦ ec53021_7088_1_852 e₁ e₂ e₃ q

@[reducible] noncomputable def ec53021_7088_1_871 :
    Nat → Nat → Nat :=
  fun (e₂ q : Nat) ↦ ec53021_7088_1_860 e₂ q

@[reducible] noncomputable def ec53021_7088_1_873 :
    Nat → Nat → Nat → Nat :=
  fun (e₁ e₂ q : Nat) ↦ ec53021_7088_1_861 e₁ e₂ q

@[reducible] noncomputable def ec53021_7088_1_875 :
    Nat → Nat → Nat → Nat → Nat :=
  fun (e₁ e₂ e₃ q : Nat) ↦ ec53021_7088_1_863 e₁ e₂ e₃ q

@[reducible] noncomputable def ec53021_7088_1_882 :
    Nat → Nat → Nat → Nat :=
  fun (e₁ e₂ q : Nat) ↦ ec53021_7088_1_873 e₁ e₂ q

@[reducible] noncomputable def ec53021_7088_1_884 :
    Nat → Nat → Nat → Nat → Nat :=
  fun (e₁ e₂ e₃ q : Nat) ↦ ec53021_7088_1_875 e₁ e₂ e₃ q

@[reducible] noncomputable def ec53021_7088_1_890 :
    Nat → Nat → Nat → Nat :=
  fun (e₁ e₂ q : Nat) ↦ ec53021_7088_1_882 e₁ e₂ q

@[reducible] noncomputable def ec53021_7088_1_893 :
    Nat → Nat → Nat → Nat → Nat :=
  fun (e₁ e₂ e₃ q : Nat) ↦ ec53021_7088_1_884 e₁ e₂ e₃ q

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end


