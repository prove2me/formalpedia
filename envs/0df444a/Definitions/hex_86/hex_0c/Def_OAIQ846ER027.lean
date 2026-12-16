-- Prove2me | Definitions.hex_86.hex_0c.Def_OAIQ846ER027
-- name    : OAIQ846ER027
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T15:02:35.881484+00:00
-- url     : https://prove2.me/theorems/860c9a5f-c6a4-5dd7-b5ae-fa199775d554
-- title:
--   Definitions bundle OAIQ846ER027 of the split of OpenAI, The extended Riemann hypothesis for Dedekind zeta functions
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.ExtendedRiemannHypothesis.exists_heckeLFunction`, `OAI.NumberTheory.ExtendedRiemannHypothesis.exists_artinLFunction` and `OAI.NumberTheory.ERH.extended_riemann_hypothesis`, carved from OpenAI's openai/math development (OpenAI, *The extended Riemann hypothesis for Dedekind zeta functions*, OpenAI Math Release, December 11, 2026, result family 384, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 839 declarations of OpenAI's Lean: 680 definitions, 4 inductive types or structures and 155 theorems. The definitions and types are `OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.PulseSaturation`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Realization`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Realization.Priced`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Realization.lows`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Realization.o`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Realization.out`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Realization.reduced`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Realization.star`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Realization.z`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.SeedBank.Raw`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Setup.MirrorBudget`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Setup.map`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.Cong`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.Deep`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.High`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.Ready`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.Tight`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.ask`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.cap`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.ec95076_10076_1_0`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.ec95076_10076_1_110`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.ec95076_10076_1_116`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.ec95076_10076_1_117`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.ec95076_10076_1_192`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.ec95076_10076_1_248`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.ec95076_10076_1_271`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.ec95076_10076_1_274`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.ec95076_10076_1_289`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.ec95076_10076_1_303`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.ec95076_10076_1_309`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.ec95076_10076_1_321`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.ec95076_10076_1_33`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.ec95076_10076_1_336`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.ec95076_10076_1_34`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.ec95076_10076_1_37`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.ec95076_10076_1_575`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.ec95076_10076_1_576`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.ec95076_10076_1_578`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.ec95076_10076_1_581`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.ec95076_10076_1_584` and 644 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`ExtendedRiemannHypothesis_Resonance_CircuitMap`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Resonance/CircuitMap.lean), [`ExtendedRiemannHypothesis_Resonance_Integration_Digits`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Resonance/Integration/Digits.lean), [`ExtendedRiemannHypothesis_Resonance_Integration_Realization`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Resonance/Integration/Realization.lean), [`ExtendedRiemannHypothesis_Resonance_Propagate_Engine`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Resonance/Propagate/Engine.lean), [`ExtendedRiemannHypothesis_Resonance_Propagate_LowBand`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Resonance/Propagate/LowBand.lean), [`ExtendedRiemannHypothesis_Resonance_Secant_Spec`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Resonance/Secant/Spec.lean), [`ExtendedRiemannHypothesis_Resonance_Seed_Bank`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Resonance/Seed/Bank.lean), [`ExtendedRiemannHypothesis_Resonance_Tangent_Grades`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Resonance/Tangent/Grades.lean), [`ExtendedRiemannHypothesis_Resonance_Tangent_Locate`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Resonance/Tangent/Locate.lean), [`ExtendedRiemannHypothesis_Resonance_Tangent_Split`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Resonance/Tangent/Split.lean), [`Transcendence_Arith_Scl_Rules`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Arith/Scl/Rules.lean).
--
--   **Imports.** It imports the bundles `OAIQ846ER013`, `OAIQ846ER014`, `OAIQ846ER015` and `OAIQ846ER016` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ846ER035`, `OAIQ846ER036`, `OAIQ846ER037`, `OAIQ846ER038` and `OAIQ846ER039`; the statements `OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Realization.priced_q846`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.SeedBank.exists_split_q846` and `OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.digits_q846`; the proofs of `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Build.ec8799_2954_1_1590_q846`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.eventually_size_q846`, `OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum.ec81416_4995_1_4082_q846` and `OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.zone_pos_q846`.
-- source:
--   OpenAI, The extended Riemann hypothesis for Dedekind zeta functions, OpenAI Math Release, December 11, 2026, https://github.com/openai/math (result family 384; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/The-extended-Riemann-hypothesis-for-Dedekind-zeta-functions-December-11-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/NumberTheory at commit 0a7d702

import Lean
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.End
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Equiv
import Mathlib.Algebra.Ring.Prod
import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.Analysis.Normed.Field.WithAbs
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.Normed.Module.TransferInstance
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.ZMod.Basic
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Interval.Set.Defs
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Defs
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RamificationInertia.Ramification
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.Order.WithTop
import Definitions.hex_e0.hex_88.Def_OAIQ846ER013
import Definitions.hex_1c.hex_d1.Def_OAIQ846ER014
import Definitions.hex_ca.hex_c2.Def_OAIQ846ER015
import Definitions.hex_60.hex_cf.Def_OAIQ846ER016

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Resonance_CircuitMap
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instLattice _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.rigid_neBot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.instFiniteSpace _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Changing signal ring

A ring homomorphism can be applied pointwise to a pulse certificate.
Simultaneously we allow passing to a more informative view. This is
used when passing from an integer pulse to the leading signals in a
residue field after low residue copies.
-/

section
noncomputable section

open OAI.NumberTheory.Transcendence.Tensor (Plane)

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance

variable {q n : ℕ} {p : Params q} {E : Type} {V : View Plane E} {R : Type}
variable [CommRing R] {S : Type} [CommRing S] {V' : View Plane E}
variable (φ : R →+* S) (hv : V.center ≤ V'.center)

/-- Setup after applying a ring map in a more informative view. -/
def Setup.map (s : Setup p V n R) : Setup p V' n S where
  walls := s.walls
  ctrl := s.ctrl
  Y := sigMap φ s.Y
  hctrl := s.hctrl.mono hv
  hY := (s.hY.sigMap φ).mono_view hv

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Resonance_Seed_Bank
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.rigid_neBot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.instFiniteSpace _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# High seed: geometric payload

An interface for items 1–4 of Definition a:seed. See also the high digit circuit
(a:clock). The eventual upgrade uses the following variant.

* No signs: absorb negatives into anchor `y` and product `w`. Scramble acts before
  summing packets.
* Open sectors and endpoints. Instead of a holding cell for `w` with support bounds,
  we request virtual localization to endpoints (`localize`) and the projected product
  rule there (`agree`). This is convenient when re-splitting `x`.
* Record sector *overlap* in the right half-plane, not an integral bound.
* Sizes/counts are polynomial (in `m`, width polylog) where needed. No size restrictions
  on holding cells; no `w` width bounds.
* Two stages, via the parameter `Z` for wall height: the bank from the last multiplication
  and the bank after re-splitting the shared factors `x` with larger `Z`.
-/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance

open NumberField OAI.NumberTheory.Transcendence.Tensor

namespace SeedBank

variable {K : Type} [Field K] [NumberField K] {n : ℕ} {E : Type} (S : SeedBank K n E)

/-- Bank directly after the filtered pulse. -/
abbrev Raw (q m C : ℕ) :=
  S.ValidAt q m C (rawZ m S.M)

end SeedBank

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Scl_Rules
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X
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

local infixl:65 " +ₗ " => RealTerm.add
local prefix:75 "-ₗ " => RealTerm.neg
local infix:70 " ⋆ₗ " => RealTerm.scale

-- The shape of the following lemmas is used by a light-weight rule parser.
section

theorem log_rules (b : Bool) (x : ℝ) :
    (x ≤ 0 → 0 ≤ x → L b x = 0) ∧
    (0 ≤ x → 65536 ⋆ₗ L b x < x +ₗ (1048576 ⋆ₗ 1)) ∧
    (x ≤ 0 → 65536 ⋆ₗ L b x < (-ₗ x) +ₗ (1048576 ⋆ₗ 1)) := by
  refine ⟨?_, fun h => ?_, fun h => ?_⟩
  · intro h g; simp [le_antisymm h g, L_eq]
  · simpa [RealTerm.add, RealTerm.scale] using L_bound (b := b) h
  · simpa [RealTerm.add, RealTerm.scale, RealTerm.neg, L_neg] using L_bound (b := b) (neg_nonneg.mpr h)

/-! ## Rational scaling
A compact path for literals and multiplications/divisions by them.
We do not aim to normalize arbitrary numerical expressions.
-/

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
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Resonance_Secant_Spec
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.rigid_neBot _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenCompletionCoeSubringSubring _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenUnitsCompletionCoeSubgroupSubgroup _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Pulse saturation interface

At the completed pulse, suppose copying b to (-1,1) is still expensive in
the sense of `MirrorBudget` (cf. t:mirrorbudget). Then the joint finite-read
cost of the pulse output has the saturation lower bound needed for the digit
theorem, under explicit scale hypotheses.

This is the consequence of the manuscript saturation chapter needed here,
not the whole upper-cone saturation statement.
-/

section

open OAI.NumberTheory.Transcendence.Tensor

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance

/-- Lower bound on the price of copying b. -/
def Setup.MirrorBudget {q n : ℕ} [Fact q.Prime] {p : Params q} {E : Type} [Finite E]
    {V : View Plane E} (s : Setup p V n (ZMod q)) (J : ColdPrice (ZMod q)) : Prop :=
  n * (Real.log q * coneIntegral - (p.B ^ 110)⁻¹) ≤
    J.center (V ⊔ View.copy !₂[-1, 1] (Function.swap s.b)) - J.center V

def PulseSaturation : Prop :=
  ∀ {q : ℕ} [Fact q.Prime] {p : Params q}, 1000 * (q : ℝ) ^ 2 ≤ p.B →
  ∀ {τ : ℝ}, p.B⁻¹ ≤ τ → τ ≤ 1 →
  ∀ {n : ℕ} {E : Type} [Finite E] [Nonempty E] {V : View Plane E}
    {s : Setup p V n (ZMod q)} {o}, Pulse s o →
  ∀ {J}, s.MirrorBudget J →
  ∀ {F : Profile}, ApertureProfile F →
    n * (τ * apertureMass * Real.log q - p.B⁻¹) ≤
      J.readCost V (Function.swap o) (F.scale τ)

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Resonance_Integration_Realization
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instLattice _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.rigid_neBot _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenCompletionCoeSubringSubring _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenUnitsCompletionCoeSubgroupSubgroup _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Realizing a pulse on the initial tensor

Bundle exactly the result of applying the integer pulse construction.
For pricing, pass to the pulse on the leading residues. We'll always
treat prices allowing copies of the second vector label `A` at an
arbitrary finite set `D`. High digits will take `D` empty; low digits
will take a singleton on the positive horizontal axis.

Verify that, with the mirror bound and the pulse saturation theorem,
we obtain both the birth (including the toll for those copies) and the
saturation estimates, for all sufficiently large lane counts.
-/

section
noncomputable section

open NumberField
open OAI.NumberTheory.Transcendence.Tensor (Plane)

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance

open Primes Birth Filter

variable {K : Type} [Field K]

/-! ## Realization -/

section

variable [NumberField K] (Q : DigitPrime K)

/-- A realization of the paired pulse extending the initial tensor. -/
structure Realization (p : Params Q.q) (n : ℕ) where
  T : State
  f : Hom (Initial.start p n) T
  born : Born f (n / p.B ^ 120)
  setup : Setup p T.view n (𝓞 K × 𝓞 K)
  ctrl : setup.ctrl = Initial.ctrl ∘ f
  input : setup.Y = fun l ↦ Initial.input Q l ∘ f
  fork : Fork p n T.E (𝓞 K × 𝓞 K)
  final : fork.Final setup
  narrow : Narrow (fork.raw setup.ctrl p.k) (p.k * Real.log p.B ^ 4)
  narrow_fst : BranchNarrow fork.fst (p.k * Real.log p.B ^ 4)
  narrow_snd : BranchNarrow fork.snd (p.k * Real.log p.B ^ 4)

namespace Realization

variable {Q} {n : ℕ} {p : Params Q.q} (r : Realization Q p n)

/-- Paired integer output. -/
def out : Sig n r.T.E (𝓞 K × 𝓞 K) :=
  r.fork.raw r.setup.ctrl p.k

/-- Leading integer output, our digit observable. -/
def o : Sig n r.T.E (𝓞 K) :=
  lead r.out

/-- View with copies of the second vector label. -/
def star (D : Finset Plane) : View Plane r.T.E :=
  r.T.view ⊔ (Initial.extra D).comap r.f

variable (D : Finset Plane)

lemma le_star : r.T.center ≤ (r.star D).center :=
  sup_le_sup le_sup_left le_rfl

/-- Setup in the residue field, leading component. -/
def reduced : Setup p (r.star D) n (ZMod Q.q) :=
  r.setup.map (Q.res.comp (RingHom.fst _ _)) (r.le_star D)

variable {sa : ScaleParams} {s : Scale Q.q sa}

/-- The two price estimates needed: birth charge and standalone
saturation, the latter for every profile. -/
structure Priced (H : ColdPrice K) (J : ColdPrice (ZMod Q.q)) (d : Digit s) : Prop where
  birth (D : Finset Plane) :
    H.center r.T.view + n * Initial.toll p D ≤
      J.center (r.star D) + n * (exponent / d.R)
  saturation (D : Finset Plane) {F : Profile} :
    ApertureProfile F → Saturation Q J exponent d F (r.star D) r.o

end Realization

end

/-!
## Price estimates after realizing a pulse

See "Price of the low residues" and "The mirror estimate after splitting".
We leverage the small total birth error twice:

* the move from H to J and copying the A-vector costs (at least)
  its toll up to the birth error;
* the mirror reveal, over J and even after those copies, has high
  cost by the mirror bound, again allowing for birth error.
-/

open Reflection.Mirror

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Resonance_Integration_Digits
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenCompletionCoeSubringSubring _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenUnitsCompletionCoeSubgroupSubgroup _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Completing the digits

Combine the pulse price estimates with low propagation or extraction
of seed geometry. We get the low and high halves, the latter before
further splitting.
-/

section
noncomputable section

open OAI.NumberTheory.Transcendence.Tensor (Plane)

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance

open Primes

variable {K : Type} [Field K] [NumberField K]

/-!
## Low signals and low digits

In a low digit circuit, before or after extensions, we take one low
signal per lane: the full input value. Its residue is exactly `A`.
We check the size conditions and that the total charge is the toll
for copying the label vector `A`. With the low propagation theorem
and the required price estimates, we get a full circuit.
-/

section

variable (Q : DigitPrime K) (p : Params Q.q)
variable {sa : ScaleParams} (s : Scale Q.q sa) {n : ℕ}

namespace Realization

open NumberField

variable {Q p} (r : Realization Q p n)

/-- Low signals in the extended state. -/
def lows (l : Fin n) : Low Q r.T.E :=
  (Initial.lows Q p s l).comap r.f

variable {s}

/-- Low activation output signal built from full values. -/
def z (d : Digit s) : Sig n r.T.E (𝓞 K) :=
  fun l e ↦ Q.quotPow d.j 1 p.k * full r.out l e

end Realization

end

/-! ## High seeds -/

/-! ## Result -/

open Reflection.Mirror

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Resonance_Propagate_Engine
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.rigid_neBot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The propagation induction

An interface `Propagator` capturing the three variants of the propagation
induction: tags, knowledge of lower coefficients, convex depth.

In our implementation the full pulse circuit computes a pair (leading, full).
For Peel we do not track the lower coefficients separately; rather we
propagate knowledge bounds directly on the residual “full minus leading term”.

The inductive invariant will be a predicate `Good i x U` for

* a degree `i`;
* a signal `x`, i.e., a scalar label function (e.g. into a ring of pairs);
* a region `U` of the momentum plane.

It asserts success in attaining the target throughout `U`. We aim to
establish it for every lane of every node on the corresponding band.
For knowledge and probe depth, the invariant requires an appropriate
derivation attaining the target *simultaneously* everywhere on `U`,
not merely separate derivations for each momentum.

For Tags, the invariant asks for passing on momenta of the compactification
that are approximated rigidly by `U`, roughly including "points at infinity
of `U`". In the interface itself we only use actual plane geometry.

Fix pulse parameters, a window (of momentum per degree), the view,
and the signal ring. To carry out propagation it suffices to provide
the data below. This is proved in `Propagator.propagate`.
-/

section
noncomputable section

/-!
## Shared propagation induction

The pulse geometry ensures that the operations supplied by a
`Propagator` suffice to attain the targets at the bands of
*all* derived nodes of degree up to `k`, assuming attainment
at the input.

Proved once here for the three variants of (t:prop).
-/

/-!
## Target-depth indicators

A convenient way to request a depth bound `f` on `U` is by the target
`U.indicator f`: outside `U` this only asks for depth zero.

Both Peel and Probe use depth rules formulated to allow targets of
such crude form. We collect a few estimates used for both.
-/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Propagate

open Set OAI.NumberTheory.Transcendence.Tensor
variable {U W : Set Plane} {f : Plane → ℝ} {P : Plane}

variable {q : ℕ} {p : Params q}

/-- Reaching a target by a sum of depths need only be checked
where both depths are small. -/
lemma via_small (p : Params q) {x y : ℝ}
    (hf : P ∈ U → f P ≤ p.B ^ 4) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : P ∈ U → x ≤ p.B ^ 4 → y ≤ p.B ^ 4 → f P ≤ x + y) :
    U.indicator f P ≤ x + y := by
  refine indicator_apply_le' (fun hp => ?_) (fun _ => add_nonneg hx hy)
  rcases le_total (p.B ^ 4) x with h1 | h1
  · exact (hf hp).trans (h1.trans (le_add_of_nonneg_right hy))
  rcases le_total (p.B ^ 4) y with h2 | h2
  · exact (hf hp).trans (h2.trans (le_add_of_nonneg_left hx))
  exact h hp h1 h2

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Propagate
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Resonance_Propagate_LowBand
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.instFintypeBin _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.instInhabitedBin _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The low-digit window

Across powers up to degree k=m we will stay near horizontal
momentum 1/k per degree. The regularity assumptions on the scale
data ensure the low input gets a tag throughout the window.
-/

section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Propagate

open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes

variable {q : ℕ}

theorem ec75964_876_1_56 :
    ∀ (m n : Nat) (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell m (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true m x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true n y) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLt Bool.true Bool.false Bool.false

theorem ec75964_876_1_58 :
    ∀ (n : Nat) (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true n y) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLe Bool.true Bool.false Bool.false (nat_lit 0)

theorem ec75964_876_1_439 :
    ∀ (y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false ec75964_876_1_114) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false ec75964_876_1_114)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 64) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true (nat_lit 0) ec75964_876_1_114) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true (nat_lit 64) y) :=
  ec75964_876_1_58 (nat_lit 64) ec75964_876_1_114

theorem ec75964_876_1_549 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec75964_876_1_235 q p)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec75964_876_1_235 q p))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true (nat_lit 0) (ec75964_876_1_235 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true (nat_lit 1) y) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec75964_876_1_58 (nat_lit 1) (ec75964_876_1_235 q p)

theorem ec75964_876_1_1326 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec75964_876_1_1316 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec75964_876_1_1316 q p) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_876_1_1316 q p) (Nat.add k l) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec75964_876_1_1316 q p)

theorem ec75964_876_1_1334 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec75964_876_1_1319 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec75964_876_1_1319 q p) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_876_1_1319 q p) (Nat.add k l) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec75964_876_1_1319 q p)

theorem ec75964_876_1_1418 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec75964_876_1_111 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec75964_876_1_631 (ec75964_876_1_111 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 12) ec75964_876_1_101 ec75964_876_1_880 (Nat.add ec75964_876_1_443 ec75964_876_1_635) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec75964_876_1_631 (nat_lit 0) (ec75964_876_1_112 ec75964_876_1_21) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec75964_876_1_906) (ec75964_876_1_911 ec75964_876_1_21 ec75964_876_1_631 ec75964_876_1_414 ec75964_876_1_910) (nat_lit 0) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec75964_876_1_906 ec75964_876_1_443 ec75964_876_1_635 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec75964_876_1_906 ec75964_876_1_232 Bool.true (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec75964_876_1_906 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec75964_876_1_114 (nat_lit 0) ec75964_876_1_127 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec75964_876_1_906) (ec75964_876_1_909 (nat_lit 1) ec75964_876_1_114 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) ec75964_876_1_1245) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec75964_876_1_906 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec75964_876_1_114) ec75964_876_1_631 ec75964_876_1_246 ec75964_876_1_280 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec75964_876_1_906 ec75964_876_1_114 ec75964_876_1_138 (nat_lit 2) (ec75964_876_1_911 (nat_lit 1) ec75964_876_1_114 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) ec75964_876_1_1245)) (ec75964_876_1_909 ec75964_876_1_21 ec75964_876_1_631 ec75964_876_1_414 ec75964_876_1_910) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec75964_876_1_631 ec75964_876_1_114 Bool.false (nat_lit 2) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 2)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLe ec75964_876_1_98 (ec75964_876_1_41 q p) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.k_ge q p))

theorem ec75964_876_1_1419 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec75964_876_1_111 q p)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ (ec75964_876_1_213 q p).2.1 (ec75964_876_1_1418 q p)

theorem ec75964_876_1_1420 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec75964_876_1_111 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec75964_876_1_23 q p)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.true (ec75964_876_1_111 q p) (ec75964_876_1_23 q p) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.k_le q p) (ec75964_876_1_1418 q p)

theorem ec75964_876_1_1441 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_876_1_1319 q p) (Nat.add ec75964_876_1_1168 ec75964_876_1_1111) (Bool.or Bool.true Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec75964_876_1_1333 q p ec75964_876_1_1168 ec75964_876_1_1111 Bool.true Bool.false (ec75964_876_1_1333 q p ec75964_876_1_1071 ec75964_876_1_712 Bool.false Bool.true (ec75964_876_1_1325 q p ec75964_876_1_1057 Bool.false (nat_lit 3) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec75964_876_1_1319 q p) (ec75964_876_1_195 q p) (ec75964_876_1_96 q p) ec75964_876_1_867 ec75964_876_1_808 (ec75964_876_1_1320 q p ec75964_876_1_545 (ec75964_876_1_195 q p) (ec75964_876_1_1288 q p) (ec75964_876_1_1321 q p)) (ec75964_876_1_1322 q p ec75964_876_1_330 (ec75964_876_1_96 q p) (ec75964_876_1_1246 q p) (ec75964_876_1_1412 q p)) (ec75964_876_1_1420 q p))) (ec75964_876_1_1325 q p ec75964_876_1_655 Bool.true (nat_lit 187) (ec75964_876_1_1328 q p OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec75964_876_1_114 (nat_lit 0) ec75964_876_1_638 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec75964_876_1_1319 q p)) (ec75964_876_1_1322 q p (nat_lit 1) ec75964_876_1_114 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1576)) (ec75964_876_1_1435 q p)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))) (ec75964_876_1_1333 q p ec75964_876_1_800 ec75964_876_1_933 Bool.false Bool.false (ec75964_876_1_1325 q p ec75964_876_1_722 Bool.false (nat_lit 2) (ec75964_876_1_1334 q p ec75964_876_1_219 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec75964_876_1_687 (nat_lit 0) (ec75964_876_1_1320 q p ec75964_876_1_89 ec75964_876_1_219 (ec75964_876_1_902 q p) (ec75964_876_1_1430 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec75964_876_1_1319 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule Bool.true))) (ec75964_876_1_1325 q p ec75964_876_1_917 Bool.false (nat_lit 187) (ec75964_876_1_1332 q p ec75964_876_1_114 ec75964_876_1_666 ec75964_876_1_636 ec75964_876_1_768 (ec75964_876_1_1320 q p (nat_lit 1) ec75964_876_1_114 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1576)) (ec75964_876_1_1435 q p)) (ec75964_876_1_1428 q p) ec75964_876_1_855)))

theorem ec75964_876_1_1443 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_876_1_1319 q p) ec75964_876_1_1355 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_876_1_1319 q p) (Nat.add ec75964_876_1_1297 ec75964_876_1_1355) (Bool.or Bool.true Bool.true) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec75964_876_1_1333 q p ec75964_876_1_1297 ec75964_876_1_1355 Bool.true Bool.true (ec75964_876_1_1441 q p)

theorem ec75964_876_1_1448 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_876_1_1316 q p) (Nat.add ec75964_876_1_1147 ec75964_876_1_1084) (Bool.or Bool.true Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec75964_876_1_1335 q p ec75964_876_1_1147 ec75964_876_1_1084 Bool.true Bool.false (ec75964_876_1_1335 q p ec75964_876_1_995 ec75964_876_1_715 Bool.false Bool.true (ec75964_876_1_1329 q p ec75964_876_1_969 Bool.false (nat_lit 1) (ec75964_876_1_1330 q p (ec75964_876_1_195 q p) (ec75964_876_1_96 q p) ec75964_876_1_813 ec75964_876_1_728 (ec75964_876_1_1315 q p ec75964_876_1_385 (ec75964_876_1_195 q p) (ec75964_876_1_1167 q p) (ec75964_876_1_1411 q p)) (ec75964_876_1_1317 q p ec75964_876_1_143 (ec75964_876_1_96 q p) ec75964_876_1_958 (ec75964_876_1_1425 q p)) (ec75964_876_1_1420 q p))) (ec75964_876_1_1329 q p ec75964_876_1_652 Bool.true (nat_lit 61) (ec75964_876_1_1327 q p OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec75964_876_1_114 (nat_lit 0) ec75964_876_1_629 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec75964_876_1_1316 q p)) (ec75964_876_1_1317 q p (nat_lit 1) ec75964_876_1_114 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 536)) (ec75964_876_1_1434 q p)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))) (ec75964_876_1_1335 q p ec75964_876_1_686 ec75964_876_1_916 Bool.false Bool.false (ec75964_876_1_1326 q p ec75964_876_1_219 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec75964_876_1_663 (nat_lit 0) (ec75964_876_1_1315 q p ec75964_876_1_0 ec75964_876_1_219 ec75964_876_1_370 (ec75964_876_1_1431 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec75964_876_1_1316 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule Bool.true)) (ec75964_876_1_1329 q p ec75964_876_1_912 Bool.false (nat_lit 61) (ec75964_876_1_1331 q p ec75964_876_1_114 ec75964_876_1_666 ec75964_876_1_633 ec75964_876_1_685 (ec75964_876_1_1315 q p (nat_lit 1) ec75964_876_1_114 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 536)) (ec75964_876_1_1434 q p)) (ec75964_876_1_1432 q p) ec75964_876_1_855)))

theorem ec75964_876_1_1451 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_876_1_1316 q p) ec75964_876_1_1375 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_876_1_1316 q p) (Nat.add ec75964_876_1_1285 ec75964_876_1_1375) (Bool.or Bool.true Bool.true) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec75964_876_1_1335 q p ec75964_876_1_1285 ec75964_876_1_1375 Bool.true Bool.true (ec75964_876_1_1448 q p)

theorem ec75964_876_1_1501 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec75964_876_1_111 q p)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec75964_876_1_1419 q p

theorem ec75964_876_1_1549 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec75964_876_1_111 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec75964_876_1_23 q p)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec75964_876_1_1420 q p

theorem ec75964_876_1_1766 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec75964_876_1_235 q p)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec75964_876_1_235 q p))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true (nat_lit 0) (ec75964_876_1_235 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true (nat_lit 1) y) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec75964_876_1_549 q p

theorem ec75964_910_1_465 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec75964_910_1_62 (ec75964_910_1_329 q p) ec75964_910_1_16 (ec75964_910_1_225 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec75964_910_1_344 q p ec75964_910_1_16 ec75964_910_1_52 (ec75964_910_1_225 q p) (ec75964_910_1_456 q p)

theorem ec75964_910_1_477 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 288230376151711736) ec75964_910_1_69 (ec75964_910_1_351 q p)) ec75964_910_1_52 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec75964_910_1_69 (nat_lit 1)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec75964_910_1_387 q p (nat_lit 1) ec75964_910_1_52 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 288230376151711736)) (ec75964_910_1_471 q p)

theorem ec75964_910_1_482 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec75964_910_1_114 (ec75964_910_1_401 q p) ec75964_910_1_10 (ec75964_910_1_224 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec75964_910_1_424 q p ec75964_910_1_10 ec75964_910_1_52 (ec75964_910_1_224 q p) (ec75964_910_1_478 q p)

theorem ec75964_910_1_522 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec75964_910_1_62 (ec75964_910_1_329 q p) ec75964_910_1_16 (ec75964_910_1_225 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec75964_910_1_465 q p

theorem ec75964_910_1_531 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 288230376151711736) ec75964_910_1_69 (ec75964_910_1_351 q p)) ec75964_910_1_52 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec75964_910_1_69 (nat_lit 1)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec75964_910_1_477 q p

theorem ec75964_910_1_533 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 180143985094819840) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 180143985094819840) ec75964_910_1_120 (ec75964_910_1_446 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 180143985094819840) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 180143985094819840) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 180143985094819840) ec75964_910_1_120 (ec75964_910_1_446 q p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec75964_910_1_120 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec75964_910_1_448 q p

theorem ec75964_910_1_534 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 180143985094819840) ec75964_910_1_120 (ec75964_910_1_446 q p) ec75964_910_1_37 (ec75964_910_1_399 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec75964_910_1_484 q p

theorem ec75964_910_1_535 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 288230376151711736) ec75964_910_1_69 (ec75964_910_1_351 q p) ec75964_910_1_69 (ec75964_910_1_351 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec75964_910_1_388 q p

theorem ec75964_910_1_545 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec75964_910_1_114 (ec75964_910_1_401 q p) ec75964_910_1_114 (ec75964_910_1_401 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec75964_910_1_426 q p

theorem ec75964_910_1_546 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec75964_910_1_450 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec75964_910_1_450 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec75964_910_1_454 q p

theorem ec75964_910_1_549 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec75964_910_1_62 (ec75964_910_1_329 q p) ec75964_910_1_62 (ec75964_910_1_329 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec75964_910_1_342 q p

theorem ec75964_910_1_550 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec75964_910_1_62 (ec75964_910_1_329 q p) ec75964_910_1_31 (ec75964_910_1_277 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec75964_910_1_456 q p

theorem ec75964_910_1_554 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 288230376151711736) ec75964_910_1_69 (ec75964_910_1_351 q p) ec75964_910_1_28 (ec75964_910_1_315 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec75964_910_1_462 q p

theorem ec75964_910_1_557 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec75964_910_1_114 (ec75964_910_1_401 q p) ec75964_910_1_10 (ec75964_910_1_224 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec75964_910_1_482 q p

theorem ec75964_910_1_559 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec75964_910_1_114 (ec75964_910_1_401 q p) ec75964_910_1_65 (ec75964_910_1_327 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec75964_910_1_468 q p

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Propagate
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Resonance_Tangent_Locate
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.rigid_neBot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.instCoeFunForallPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.instFintypeBin _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.instInhabitedBin _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instIsFiniteMeasurePlaneAngular _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instNontrivial _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Tent.mask_headProfile _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.coe_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.coe_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.hull_singleton _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_seg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_at_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_seg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.zero_mem _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Graded.degreeView_rel _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Low.dest_comap _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.profile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.scale_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.shift_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.sideProfile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.coord_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_coord _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_s _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.zero_coord _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.const_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.evalLat_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.evalLinear_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finInf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finSup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.inf'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.inf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.mk_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.neg_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.nsmul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.preScale_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.rescale_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.smul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sub_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sum_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sup'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.zsmul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.add_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.apply_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.dual_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.evalLinear_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.mk_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.neg_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.neg_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.pl_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.prodIso_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.prodIso_symm_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.rescale_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.siteLinear_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.smul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.smul_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sub_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sub_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sum_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sum_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.zero_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.finset_inf'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.inf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.sup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.fold_page1 _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.fold_page2 _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.norm_tip _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_one _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_reflY _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_symm _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psiPL_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Propagate.Window.trims_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.mem_retained _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_read _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_withLows _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.axis_inner _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.inner_axis _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.scaleSites_one _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.fee_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_eq_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Numerical localization

Here we prove t:loc's numerical core: the affine bound is dominated
globally, and possible shallowness against the bound is confined to a
zone which is additive in the degree. Profiles are measured in units of
the small parameter c.
-/

section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent
open OAI.NumberTheory.Transcendence.Tensor (Plane)

variable {q : ℕ} {p : Params q} (l : Tangent p p.psi)

variable {l} {i j : ℕ} {P Q : Plane}

theorem slope_decomp (hi : 1 ≤ i) :
    l.aff i P = i * (l.A * (P 0 / i) + l.C) -
      p.kappa * (2 * p.T * P 0 + P 1) := by
  have h : 0 < (i : ℝ) := by positivity
  unfold aff
  field_simp

theorem aff_support (hi : 1 ≤ i) (hin : P 0 / i ∈ Set.Icc 1 (q : ℝ)) :
    l.aff i P + p.kappa * (2 * p.T * P 0 + P 1) ≤ i * p.psi (P 0 / i) := by
  rw [slope_decomp hi, sub_add_cancel]
  exact mul_le_mul_of_nonneg_left (l.support _ hin) (by positivity)

theorem tilt_horiz : p.kappa * p.T = p.sigma :=
  div_mul_cancel₀ _ p.T_pos.ne'

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
theorem aff_global :
    l.aff i P ≤ |P 0| + p.kappa * max 0 (-p.T * P 0 - P 1) := by
  have hs : |l.A - p.sigma| ≤ 1 := by
    have : p.sigma ≤ 1 := by exact (@Classical.byContradiction (@LE.le Real Real.instLE (@Inv.inv Real Real.instInv (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 45) (instOfNatNat (nat_lit 45))))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) fun (h : Not (@LE.le Real Real.instLE (@Inv.inv Real Real.instInv (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 45) (instOfNatNat (nat_lit 45))))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 364) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 364) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 364) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up
    (nat_lit 364) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 45) (instOfNatNat (nat_lit 45))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 364) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 364))))) (Nat.add (Nat.add (Nat.mul (Nat.succ (nat_lit 44)) (Nat.add (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) (nat_lit 1)))) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) (nat_lit 1)))))) (Nat.add (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up
    (nat_lit 364) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) (nat_lit 1))) (nat_lit 0))) (Nat.add (Nat.mul (Nat.succ (nat_lit 44)) (Nat.add (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) (nat_lit 1)))) (nat_lit 1)))) (Nat.add (Nat.mul (nat_lit 45) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) (nat_lit 1)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 364) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up
    (nat_lit 364) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 364) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 364) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 45) (instOfNatNat (nat_lit 45))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 364) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 364)))))) (Nat.add (Nat.mul (Nat.succ (nat_lit 44)) (Nat.add (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) (nat_lit 1)))) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up
    (nat_lit 364) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) (nat_lit 1)))))) (Nat.add (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) (nat_lit 1))) (nat_lit 0))) (Nat.add (Nat.mul (Nat.succ (nat_lit 44)) (Nat.add (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) (nat_lit 1)))) (nat_lit 1)))) (Nat.add (Nat.mul (nat_lit 45) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up
    (nat_lit 364) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) (nat_lit 1))))) Bool.true Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 364) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 364) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 364) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 45) (instOfNatNat (nat_lit 45))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 364) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil
    (nat_lit 364)))))) (Nat.mul (Nat.succ (nat_lit 44)) (Nat.add (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) (nat_lit 1)))) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) (nat_lit 1)))))) (Nat.add (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) (nat_lit 1))) (nat_lit 0)) Bool.false Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 364) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 364)
    (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 364) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 45) (instOfNatNat (nat_lit 45))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 364) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 364)))))) (Nat.add (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) (nat_lit 1)))) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up
    (nat_lit 364) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) (nat_lit 1))))) Bool.false (nat_lit 44) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 364) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 364) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 364) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 45) (instOfNatNat (nat_lit 45))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 364) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 364)))))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))
    (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) (nat_lit 1)))) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 364) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 364) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 364) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up
    (nat_lit 364) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 45) (instOfNatNat (nat_lit 45))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 364) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 364))))) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 364)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 364) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 364) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 364) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true
    (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 45) (instOfNatNat (nat_lit 45))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 364) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 364))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 45) (instOfNatNat (nat_lit 45))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 364) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 364))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 364) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 364) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up
    (nat_lit 364) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 364) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 45) (instOfNatNat (nat_lit 45))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 364) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 364))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 364) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat
    (nat_lit 45) (instOfNatNat (nat_lit 45))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 364) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 364)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 364) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 364) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 364) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 45) (instOfNatNat (nat_lit 45))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 364) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil
    (nat_lit 364))))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 364) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 364) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 364) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 45) (instOfNatNat (nat_lit 45))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 364) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 364))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true
    (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 364) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 45) (instOfNatNat (nat_lit 45))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 364) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 364)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 364) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 364) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 364) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) (nat_lit 1))
    (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 45) (instOfNatNat (nat_lit 45))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 364) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 364))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@Nat.cast Real Real.instNatCast (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.k q p))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@Nat.cast Real Real.instNatCast (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.k q p)))
    (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) Bool.false (nat_lit 1) (nat_lit 0) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.logTwo)) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.true (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@Nat.cast Real Real.instNatCast (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.k q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLe (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat
    (nat_lit 2))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.k q p) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.k_ge q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)))) (Nat.add (Nat.mul (Nat.succ (nat_lit 1)) (Nat.add (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1))) (nat_lit 1)))) (Nat.add (Nat.mul (nat_lit 2) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1))) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos
    (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1))))) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons
    (nat_lit 12) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil
    (nat_lit 12))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)))))) (nat_lit 0) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat
    (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))))) (Nat.mul (Nat.succ (nat_lit 1)) (Nat.add (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1))) (nat_lit 1)))) (Nat.add (Nat.mul (nat_lit 2) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1))) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)))) Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real
    (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))))) (Nat.add (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1))) (nat_lit 1))) Bool.true (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil
    (nat_lit 12))))) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1))) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons
    (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)))) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil
    (nat_lit 12)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))))))) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev
    (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (Nat.mul (nat_lit 2) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1))) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos
    (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1))) (nat_lit 1)) (nat_lit 2) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up
    (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)))) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons
    (nat_lit 12) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil
    (nat_lit 12)))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up
    (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) Bool.false (nat_lit 2) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 2)))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.true (@Nat.cast Real Real.instNatCast (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.k q p)) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.k_le q p)
    (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@Nat.cast Real Real.instNatCast (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.k q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)))) (Nat.add (Nat.mul (Nat.succ (nat_lit 1)) (Nat.add (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up
    (nat_lit 12) (nat_lit 1))) (nat_lit 1)))) (Nat.add (Nat.mul (nat_lit 2) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1))) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1))))) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up
    (nat_lit 12) (nat_lit 1)) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast
    (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)))))) (nat_lit 0) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12)
    (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))))) (Nat.mul (Nat.succ (nat_lit 1)) (Nat.add (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1))) (nat_lit 1)))) (Nat.add (Nat.mul (nat_lit 2) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1))) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)))) Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk
    (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))))) (Nat.add (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1))) (nat_lit 1))) Bool.true (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast
    (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))))) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1))) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (nat_lit 1) (@OfNat.ofNat Real
    (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)))) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real
    (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))
    (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))))))) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat
    (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (Nat.mul (nat_lit 2) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1))) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil
    (nat_lit 12))))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1))) (nat_lit 1)) (nat_lit 2) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)))) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons
    (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) (@OfNat.ofNat Real (nat_lit 2)
    (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat
    (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))
    (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) Bool.false (nat_lit 2) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 2)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLe (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.k q p) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.k_ge q p))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 364) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 364) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 364) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat
    (nat_lit 45) (instOfNatNat (nat_lit 45))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 364) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 364)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 45) (instOfNatNat (nat_lit 45))))) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) (nat_lit 1))) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 364) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 364) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true
    (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 364) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 45) (instOfNatNat (nat_lit 45))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 364) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 364))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 45) (instOfNatNat (nat_lit 45))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 364) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 364))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 364) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up
    (nat_lit 364) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 364) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 364) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 45) (instOfNatNat (nat_lit 45))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 364) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 364))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 364) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up
    (nat_lit 364) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 45) (instOfNatNat (nat_lit 45))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 364) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 364)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 364) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 364) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 364) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p)
    (@OfNat.ofNat Nat (nat_lit 45) (instOfNatNat (nat_lit 45))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 364) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 364)))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 364) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 364) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 364) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 45) (instOfNatNat (nat_lit 45))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 364) (nat_lit 1) (@OfNat.ofNat Real
    (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 364))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 45) (instOfNatNat (nat_lit 45))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@Inv.inv Real Real.instInv (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 45) (instOfNatNat (nat_lit 45)))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8)))) (Nat.add (Nat.add (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (nat_lit 1))) (Nat.add (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg
    (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 45) (instOfNatNat (nat_lit 45))))) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real
    (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 45) (instOfNatNat (nat_lit 45))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@Inv.inv Real Real.instInv (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 45) (instOfNatNat (nat_lit 45)))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 45) (instOfNatNat (nat_lit 45))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@Inv.inv Real Real.instInv (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 45) (instOfNatNat (nat_lit 45)))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full
    (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 45) (instOfNatNat (nat_lit 45))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@Inv.inv Real Real.instInv (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 45) (instOfNatNat (nat_lit 45)))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true
    (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 45) (instOfNatNat (nat_lit 45))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@Inv.inv Real Real.instInv (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 45) (instOfNatNat (nat_lit 45)))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8)))))) (nat_lit 0) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 45) (instOfNatNat (nat_lit 45))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons
    (nat_lit 8) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@Inv.inv Real Real.instInv (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 45) (instOfNatNat (nat_lit 45)))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8))))) (Nat.add (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (nat_lit 1))) (Nat.add (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)))) Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up
    (nat_lit 8) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 45) (instOfNatNat (nat_lit 45))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@Inv.inv Real Real.instInv (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 45) (instOfNatNat (nat_lit 45)))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8))))) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@Inv.inv Real Real.instInv (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 45) (instOfNatNat (nat_lit 45)))))) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk
    (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 45) (instOfNatNat (nat_lit 45))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@Inv.inv Real Real.instInv (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 45) (instOfNatNat (nat_lit 45)))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real
    (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 45) (instOfNatNat (nat_lit 45))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@Inv.inv Real Real.instInv (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 45) (instOfNatNat (nat_lit 45)))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8)))) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@Inv.inv Real Real.instInv (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 45) (instOfNatNat (nat_lit 45)))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true
    (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 45) (instOfNatNat (nat_lit 45))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@Inv.inv Real Real.instInv (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 45) (instOfNatNat (nat_lit 45)))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 45) (instOfNatNat (nat_lit 45))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@Inv.inv Real Real.instInv (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 45) (instOfNatNat (nat_lit 45)))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil
    (nat_lit 8))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 45) (instOfNatNat (nat_lit 45))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@Inv.inv Real Real.instInv (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 45) (instOfNatNat (nat_lit 45)))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@Inv.inv Real Real.instInv (@HPow.hPow Real Nat Real (@instHPow Real Nat
    (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 45) (instOfNatNat (nat_lit 45)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule Bool.true)) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLt Bool.true (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@Inv.inv Real Real.instInv (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 45) (instOfNatNat (nat_lit 45))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe (@Inv.inv Real Real.instInv (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 45) (instOfNatNat (nat_lit 45))))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) h) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up
    (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 45) (instOfNatNat (nat_lit 45))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@Inv.inv Real Real.instInv (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 45) (instOfNatNat (nat_lit 45)))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@Inv.inv Real Real.instInv (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 45) (instOfNatNat (nat_lit 45)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real
    (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 45) (instOfNatNat (nat_lit 45)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 45) (instOfNatNat (nat_lit 45))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@Inv.inv Real Real.instInv (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real
    (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 45) (instOfNatNat (nat_lit 45)))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8)))) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@Inv.inv Real Real.instInv (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 45) (instOfNatNat (nat_lit 45)))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 45) (instOfNatNat (nat_lit 45))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@Inv.inv Real Real.instInv (@HPow.hPow Real Nat Real (@instHPow Real Nat
    (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 45) (instOfNatNat (nat_lit 45)))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 45) (instOfNatNat (nat_lit 45))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@Inv.inv Real Real.instInv (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 45) (instOfNatNat (nat_lit 45)))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true
    (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 45) (instOfNatNat (nat_lit 45))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@Inv.inv Real Real.instInv (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 45) (instOfNatNat (nat_lit 45)))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 45) (instOfNatNat (nat_lit 45))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true
    (@Inv.inv Real Real.instInv (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 45) (instOfNatNat (nat_lit 45)))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 45) (instOfNatNat (nat_lit 45))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@Inv.inv Real Real.instInv (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 45) (instOfNatNat (nat_lit 45)))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up
    (nat_lit 8) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 45) (instOfNatNat (nat_lit 45))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@Inv.inv Real Real.instInv (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 45) (instOfNatNat (nat_lit 45)))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.inv_rules Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 45) (instOfNatNat (nat_lit 45))))).1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 364) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 364)
    (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 364) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 45) (instOfNatNat (nat_lit 45))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 364) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 364)))))) (Nat.mul (Nat.succ (nat_lit 44)) (Nat.add (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) (nat_lit 1)))) (nat_lit 1)))) (Nat.add (Nat.mul (nat_lit 45) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up
    (nat_lit 364) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) (nat_lit 1)))) Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 364) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 364) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 364) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid)))
    (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 45) (instOfNatNat (nat_lit 45))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 364) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 364)))))) (Nat.add (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) (nat_lit 1)))) (nat_lit 1))) Bool.true (nat_lit 44) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 364) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 364) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 364) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true
    (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 45) (instOfNatNat (nat_lit 45))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 364) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 364)))))) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) (nat_lit 1)))) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 364) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 364) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p))
    (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 364) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 45) (instOfNatNat (nat_lit 45))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 364) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 364))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 364) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 364) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 364) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true
    (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 45) (instOfNatNat (nat_lit 45))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 364) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 364))))) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 364)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 364) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 364) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 364) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real
    (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 45) (instOfNatNat (nat_lit 45))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 364) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 364))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 45) (instOfNatNat (nat_lit 45))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 364) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 364))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 364) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 364) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true
    (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 364) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 45) (instOfNatNat (nat_lit 45))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 364) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 364))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 364) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 45) (instOfNatNat (nat_lit 45))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons
    (nat_lit 364) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 364)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 364) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 364) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 364) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 45) (instOfNatNat (nat_lit 45))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 364) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 364))))))))) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))
    (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 364) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 364) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 364) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 45) (instOfNatNat (nat_lit 45))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 364) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 364)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 45) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p)))
    (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 45) (instOfNatNat (nat_lit 45))))) (Nat.mul (nat_lit 45) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 364) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 364) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up
    (nat_lit 364) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 364) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 45) (instOfNatNat (nat_lit 45))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 364) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 364)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) (nat_lit 1)))) (nat_lit 45) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 364)
    (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 364) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 364) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 45) (instOfNatNat (nat_lit 45))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 364) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 364))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons
    (nat_lit 364) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 45) (instOfNatNat (nat_lit 45))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 364) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 364)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 364) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 364) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 364) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real
    (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 45) (instOfNatNat (nat_lit 45))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 364) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 364)))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 364) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 364) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 364) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 45) (instOfNatNat (nat_lit 45))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons
    (nat_lit 364) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 364))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 45) (instOfNatNat (nat_lit 45))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 364) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 364))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 364) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 364) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 364) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up
    (nat_lit 364) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 45) (instOfNatNat (nat_lit 45))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 364) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 364))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 364) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 45) (instOfNatNat (nat_lit 45))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 364) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 364)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full
    (nat_lit 364) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 364) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 364) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 45) (instOfNatNat (nat_lit 45))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 364) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 364)))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.true (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 45) (instOfNatNat (nat_lit 45))) (@Eq.refl Bool Bool.true)).2.2.1))) (@Eq.refl Bool Bool.true))
    rw [abs_le]
    exact ⟨by linarith [l.A_mem.1], by linarith [l.A_mem.2, p.sigma_pos]⟩
  calc
    _ = (l.A - p.sigma) * P 0 + i * l.C + p.kappa * (-p.T * P 0 - P 1) := by
      unfold aff
      rw [← tilt_horiz]
      ring
    _ ≤ _ := by
      apply add_le_add _ (mul_le_mul_of_nonneg_left (le_max_right ..) p.kappa_pos.le)
      apply le_trans (add_le_of_nonpos_right
        (mul_nonpos_of_nonneg_of_nonpos (by positivity) l.C_nonpos))
      apply le_trans (le_abs_self _)
      rw [abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) hs

theorem ec95076_6915_1_14 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (n : Nat), @Eq Bool (Nat.ble (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec95076_6915_1_6 q p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec95076_6915_1_6 q p) n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec95076_6915_1_6 q p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec95076_6915_1_6 q p) n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec95076_6915_1_6 q p) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec95076_6915_1_6 q p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec95076_6915_1_6 q p) → @LE.le Real Real.instLE (ec95076_6915_1_6 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec95076_6915_1_6 q p) n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.true (ec95076_6915_1_6 q p)

@[reducible] noncomputable def ec95076_6915_1_25 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec95076_6915_1_13

@[reducible] noncomputable def ec95076_6915_1_27 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec95076_6915_1_19

@[reducible] noncomputable def ec95076_6915_1_28 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec95076_6915_1_19

@[reducible] noncomputable def ec95076_6915_1_29 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec95076_6915_1_13

@[reducible] noncomputable def ec95076_6915_1_33 :
    Nat :=
  ec95076_6915_1_29 (nat_lit 1)

@[reducible] noncomputable def ec95076_6915_1_35 :
    Nat :=
  ec95076_6915_1_28 (nat_lit 1)

@[reducible] noncomputable def ec95076_6915_1_36 :
    Nat :=
  ec95076_6915_1_25 (nat_lit 1)

@[reducible] noncomputable def ec95076_6915_1_37 :
    Nat :=
  ec95076_6915_1_27 (nat_lit 1)

@[reducible] noncomputable def ec95076_6915_1_41 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec95076_6915_1_40

@[reducible] noncomputable def ec95076_6915_1_42 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec95076_6915_1_34

@[reducible] noncomputable def ec95076_6915_1_43 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec95076_6915_1_32

@[reducible] noncomputable def ec95076_6915_1_44 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec95076_6915_1_31

@[reducible] noncomputable def ec95076_6915_1_45 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec95076_6915_1_39

@[reducible] noncomputable def ec95076_6915_1_47 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec95076_6915_1_40

@[reducible] noncomputable def ec95076_6915_1_48 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec95076_6915_1_34

@[reducible] noncomputable def ec95076_6915_1_49 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec95076_6915_1_39

@[reducible] noncomputable def ec95076_6915_1_53 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec95076_6915_1_31

@[reducible] noncomputable def ec95076_6915_1_54 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec95076_6915_1_32

@[reducible] noncomputable def ec95076_6915_1_55 :
    Nat :=
  Nat.mul (nat_lit 10000) ec95076_6915_1_37

@[reducible] noncomputable def ec95076_6915_1_56 :
    Nat :=
  ec95076_6915_1_41 (nat_lit 1)

@[reducible] noncomputable def ec95076_6915_1_57 :
    Nat :=
  ec95076_6915_1_53 (nat_lit 1)

@[reducible] noncomputable def ec95076_6915_1_58 :
    Nat :=
  Nat.add (nat_lit 0) ec95076_6915_1_35

@[reducible] noncomputable def ec95076_6915_1_59 :
    Nat :=
  ec95076_6915_1_48 (nat_lit 1)

@[reducible] noncomputable def ec95076_6915_1_61 :
    Nat :=
  ec95076_6915_1_29 ec95076_6915_1_2

@[reducible] noncomputable def ec95076_6915_1_62 :
    Nat :=
  ec95076_6915_1_44 (nat_lit 1)

@[reducible] noncomputable def ec95076_6915_1_63 :
    Nat :=
  ec95076_6915_1_28 ec95076_6915_1_0

@[reducible] noncomputable def ec95076_6915_1_64 :
    Nat :=
  ec95076_6915_1_47 (nat_lit 1)

@[reducible] noncomputable def ec95076_6915_1_66 :
    Nat :=
  Nat.add (nat_lit 0) ec95076_6915_1_33

@[reducible] noncomputable def ec95076_6915_1_67 :
    Nat :=
  Nat.mul (nat_lit 2) ec95076_6915_1_36

@[reducible] noncomputable def ec95076_6915_1_68 :
    Nat :=
  ec95076_6915_1_43 (nat_lit 1)

@[reducible] noncomputable def ec95076_6915_1_70 :
    Nat :=
  ec95076_6915_1_49 (nat_lit 1)

@[reducible] noncomputable def ec95076_6915_1_71 :
    Nat :=
  ec95076_6915_1_54 (nat_lit 1)

@[reducible] noncomputable def ec95076_6915_1_72 :
    Nat :=
  ec95076_6915_1_45 (nat_lit 1)

@[reducible] noncomputable def ec95076_6915_1_73 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec95076_6915_1_65

@[reducible] noncomputable def ec95076_6915_1_74 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec95076_6915_1_65

@[reducible] noncomputable def ec95076_6915_1_75 :
    Nat :=
  ec95076_6915_1_48 ec95076_6915_1_7

@[reducible] noncomputable def ec95076_6915_1_76 :
    Nat :=
  ec95076_6915_1_49 ec95076_6915_1_0

@[reducible] noncomputable def ec95076_6915_1_77 :
    Nat :=
  ec95076_6915_1_47 ec95076_6915_1_4

@[reducible] noncomputable def ec95076_6915_1_79 :
    Nat :=
  ec95076_6915_1_53 ec95076_6915_1_5

@[reducible] noncomputable def ec95076_6915_1_82 :
    Nat :=
  Nat.mul (nat_lit 120) ec95076_6915_1_56

@[reducible] noncomputable def ec95076_6915_1_84 :
    Nat :=
  ec95076_6915_1_54 ec95076_6915_1_1

@[reducible] noncomputable def ec95076_6915_1_85 :
    Nat :=
  ec95076_6915_1_73 (nat_lit 1)

@[reducible] noncomputable def ec95076_6915_1_86 :
    Nat :=
  ec95076_6915_1_42 ec95076_6915_1_7

@[reducible] noncomputable def ec95076_6915_1_87 :
    Nat :=
  Nat.mul (nat_lit 120) ec95076_6915_1_64

@[reducible] noncomputable def ec95076_6915_1_89 :
    Nat :=
  ec95076_6915_1_74 (nat_lit 1)

theorem ec95076_6915_1_90 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (@Nat.cast Real Real.instNatCast (ec95076_6915_1_9 q p)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLe (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (ec95076_6915_1_9 q p) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.k_ge q p)

@[reducible] noncomputable def ec95076_6915_1_92 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 1)) ec95076_6915_1_66

@[reducible] noncomputable def ec95076_6915_1_93 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 9999)) ec95076_6915_1_58

@[reducible] noncomputable def ec95076_6915_1_94 :
    Nat :=
  ec95076_6915_1_49 ec95076_6915_1_19

@[reducible] noncomputable def ec95076_6915_1_95 :
    Nat :=
  ec95076_6915_1_48 ec95076_6915_1_16

@[reducible] noncomputable def ec95076_6915_1_96 :
    Nat :=
  ec95076_6915_1_44 ec95076_6915_1_18

@[reducible] noncomputable def ec95076_6915_1_97 :
    Nat :=
  ec95076_6915_1_47 ec95076_6915_1_23

@[reducible] noncomputable def ec95076_6915_1_98 :
    Nat :=
  ec95076_6915_1_73 ec95076_6915_1_3

@[reducible] noncomputable def ec95076_6915_1_99 :
    Nat :=
  ec95076_6915_1_42 ec95076_6915_1_16

@[reducible] noncomputable def ec95076_6915_1_100 :
    Nat :=
  ec95076_6915_1_41 ec95076_6915_1_23

@[reducible] noncomputable def ec95076_6915_1_101 :
    Nat :=
  ec95076_6915_1_45 ec95076_6915_1_19

@[reducible] noncomputable def ec95076_6915_1_102 :
    Nat :=
  ec95076_6915_1_54 ec95076_6915_1_20

@[reducible] noncomputable def ec95076_6915_1_103 :
    Nat :=
  Nat.mul (nat_lit 45) ec95076_6915_1_86

@[reducible] noncomputable def ec95076_6915_1_104 :
    Nat :=
  ec95076_6915_1_43 ec95076_6915_1_20

@[reducible] noncomputable def ec95076_6915_1_105 :
    Nat :=
  ec95076_6915_1_74 ec95076_6915_1_3

@[reducible] noncomputable def ec95076_6915_1_106 :
    Nat :=
  Nat.mul (nat_lit 45) ec95076_6915_1_75

@[reducible] noncomputable def ec95076_6915_1_107 :
    Nat :=
  ec95076_6915_1_53 ec95076_6915_1_18

theorem ec95076_6915_1_108 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec95076_6915_1_6 q p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec95076_6915_1_6 q p) ec95076_6915_1_17)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec95076_6915_1_6 q p) ec95076_6915_1_17)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec95076_6915_1_17 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec95076_6915_1_6 q p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec95076_6915_1_6 q p) → @LE.le Real Real.instLE (ec95076_6915_1_6 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec95076_6915_1_6 q p) ec95076_6915_1_17) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ (ec95076_6915_1_14 q p ec95076_6915_1_17 (@Eq.refl Bool Bool.true)).2

@[reducible] noncomputable def ec95076_6915_1_109 :
    Nat :=
  ec95076_6915_1_73 ec95076_6915_1_15

@[reducible] noncomputable def ec95076_6915_1_110 :
    Nat :=
  Nat.mul (nat_lit 120) ec95076_6915_1_104

@[reducible] noncomputable def ec95076_6915_1_111 :
    Nat :=
  Nat.mul (nat_lit 45) ec95076_6915_1_98

@[reducible] noncomputable def ec95076_6915_1_112 :
    Nat :=
  ec95076_6915_1_74 ec95076_6915_1_15

@[reducible] noncomputable def ec95076_6915_1_113 :
    Nat :=
  Nat.add (nat_lit 0) ec95076_6915_1_105

@[reducible] noncomputable def ec95076_6915_1_114 :
    Nat :=
  Nat.mul (nat_lit 5000) ec95076_6915_1_101

@[reducible] noncomputable def ec95076_6915_1_115 :
    Nat :=
  Nat.mul (nat_lit 120) ec95076_6915_1_98

@[reducible] noncomputable def ec95076_6915_1_117 :
    Nat :=
  Nat.mul (nat_lit 45) ec95076_6915_1_96

@[reducible] noncomputable def ec95076_6915_1_118 :
    Nat :=
  Nat.mul (nat_lit 5000) ec95076_6915_1_98

@[reducible] noncomputable def ec95076_6915_1_119 :
    Nat :=
  ec95076_6915_1_74 ec95076_6915_1_38

@[reducible] noncomputable def ec95076_6915_1_120 :
    Nat :=
  ec95076_6915_1_73 ec95076_6915_1_38

@[reducible] noncomputable def ec95076_6915_1_121 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 5164)) ec95076_6915_1_113

@[reducible] noncomputable def ec95076_6915_1_123 :
    Nat :=
  Nat.add ec95076_6915_1_67 ec95076_6915_1_61

@[reducible] noncomputable def ec95076_6915_1_125 :
    Nat :=
  Nat.add ec95076_6915_1_55 ec95076_6915_1_63

@[reducible] noncomputable def ec95076_6915_1_134 :
    Nat :=
  Nat.add ec95076_6915_1_59 ec95076_6915_1_95

@[reducible] noncomputable def ec95076_6915_1_135 :
    Nat :=
  Nat.add ec95076_6915_1_62 ec95076_6915_1_107

@[reducible] noncomputable def ec95076_6915_1_136 :
    Nat :=
  Nat.add ec95076_6915_1_68 ec95076_6915_1_102

@[reducible] noncomputable def ec95076_6915_1_137 :
    Nat :=
  Nat.add ec95076_6915_1_72 ec95076_6915_1_94

@[reducible] noncomputable def ec95076_6915_1_140 :
    Nat :=
  Nat.add ec95076_6915_1_77 ec95076_6915_1_97

@[reducible] noncomputable def ec95076_6915_1_142 :
    Nat :=
  Nat.add ec95076_6915_1_87 ec95076_6915_1_100

@[reducible] noncomputable def ec95076_6915_1_143 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 44)) ec95076_6915_1_135

@[reducible] noncomputable def ec95076_6915_1_144 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 119)) ec95076_6915_1_136

@[reducible] noncomputable def ec95076_6915_1_145 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 4999)) ec95076_6915_1_137

@[reducible] noncomputable def ec95076_6915_1_146 :
    Nat :=
  Nat.add ec95076_6915_1_106 ec95076_6915_1_99

@[reducible] noncomputable def ec95076_6915_1_147 :
    Nat :=
  Nat.add ec95076_6915_1_85 ec95076_6915_1_111

@[reducible] noncomputable def ec95076_6915_1_148 :
    Nat :=
  Nat.add ec95076_6915_1_110 ec95076_6915_1_84

@[reducible] noncomputable def ec95076_6915_1_149 :
    Nat :=
  Nat.add ec95076_6915_1_114 ec95076_6915_1_76

@[reducible] noncomputable def ec95076_6915_1_150 :
    Nat :=
  Nat.add ec95076_6915_1_117 ec95076_6915_1_79

@[reducible] noncomputable def ec95076_6915_1_151 :
    Nat :=
  Nat.add ec95076_6915_1_89 ec95076_6915_1_112

@[reducible] noncomputable def ec95076_6915_1_154 :
    Nat :=
  Nat.add ec95076_6915_1_109 ec95076_6915_1_115

@[reducible] noncomputable def ec95076_6915_1_155 :
    Nat :=
  Nat.add ec95076_6915_1_118 ec95076_6915_1_119

theorem ec95076_6915_1_164 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec95076_6915_1_13 ec95076_6915_1_156 ec95076_6915_1_13 ec95076_6915_1_156 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 12) ec95076_6915_1_13 ec95076_6915_1_156

theorem ec95076_6915_1_165 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec95076_6915_1_13 ec95076_6915_1_156 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec95076_6915_1_13 ec95076_6915_1_156) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec95076_6915_1_13 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 12) ec95076_6915_1_13 ec95076_6915_1_156

theorem ec95076_6915_1_167 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec95076_6915_1_13 ec95076_6915_1_156 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec95076_6915_1_13 ec95076_6915_1_156) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec95076_6915_1_13 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 12) ec95076_6915_1_13 ec95076_6915_1_156

@[reducible] noncomputable def ec95076_6915_1_168 :
    Nat :=
  Nat.add ec95076_6915_1_120 ec95076_6915_1_151

theorem ec95076_6915_1_176 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 364) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 364) ec95076_6915_1_31 (ec95076_6915_1_171 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 364) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 364) ec95076_6915_1_31 (ec95076_6915_1_171 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec95076_6915_1_31 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 364) ec95076_6915_1_31 (ec95076_6915_1_171 q p)

theorem ec95076_6915_1_177 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40004) ec95076_6915_1_39 (ec95076_6915_1_169 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40004) ec95076_6915_1_39 (ec95076_6915_1_169 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec95076_6915_1_39 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 40004) ec95076_6915_1_39 (ec95076_6915_1_169 q p)

theorem ec95076_6915_1_178 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 364) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 364) ec95076_6915_1_31 (ec95076_6915_1_171 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 364) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 364) ec95076_6915_1_31 (ec95076_6915_1_171 q p) d t :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 364) ec95076_6915_1_31 (ec95076_6915_1_171 q p)

theorem ec95076_6915_1_179 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40004) ec95076_6915_1_19 ec95076_6915_1_173 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40004) ec95076_6915_1_19 ec95076_6915_1_173) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec95076_6915_1_19 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 40004) ec95076_6915_1_19 ec95076_6915_1_173

theorem ec95076_6915_1_180 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 964) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 964) ec95076_6915_1_32 (ec95076_6915_1_170 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 964) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 964) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 964) ec95076_6915_1_32 (ec95076_6915_1_170 q p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec95076_6915_1_32 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 964) ec95076_6915_1_32 (ec95076_6915_1_170 q p)

@[reducible] noncomputable def ec95076_6915_1_181 :
    Nat :=
  Nat.add ec95076_6915_1_147 ec95076_6915_1_154

theorem ec95076_6915_1_185 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40004) ec95076_6915_1_39 (ec95076_6915_1_169 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40004) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40004) ec95076_6915_1_39 (ec95076_6915_1_169 q p) d t :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 40004) ec95076_6915_1_39 (ec95076_6915_1_169 q p)

theorem ec95076_6915_1_186 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 964) ec95076_6915_1_32 (ec95076_6915_1_170 q p) ec95076_6915_1_32 (ec95076_6915_1_170 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 964) ec95076_6915_1_32 (ec95076_6915_1_170 q p)

theorem ec95076_6915_1_187 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40004) ec95076_6915_1_39 (ec95076_6915_1_169 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40004) ec95076_6915_1_39 (ec95076_6915_1_169 q p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec95076_6915_1_39 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 40004) ec95076_6915_1_39 (ec95076_6915_1_169 q p)

theorem ec95076_6915_1_188 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40004) ec95076_6915_1_39 (ec95076_6915_1_169 q p) ec95076_6915_1_39 (ec95076_6915_1_169 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 40004) ec95076_6915_1_39 (ec95076_6915_1_169 q p)

theorem ec95076_6915_1_189 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40004) ec95076_6915_1_19 ec95076_6915_1_173 ec95076_6915_1_19 ec95076_6915_1_173 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 40004) ec95076_6915_1_19 ec95076_6915_1_173

theorem ec95076_6915_1_190 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 964) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 964) ec95076_6915_1_32 (ec95076_6915_1_170 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 964) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 964) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 964) ec95076_6915_1_32 (ec95076_6915_1_170 q p) d t :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 964) ec95076_6915_1_32 (ec95076_6915_1_170 q p)

theorem ec95076_6915_1_191 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 364) ec95076_6915_1_31 (ec95076_6915_1_171 q p) ec95076_6915_1_31 (ec95076_6915_1_171 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 364) ec95076_6915_1_31 (ec95076_6915_1_171 q p)

theorem ec95076_6915_1_192 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40004) ec95076_6915_1_19 ec95076_6915_1_173 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40004) ec95076_6915_1_19 ec95076_6915_1_173) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec95076_6915_1_19 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 40004) ec95076_6915_1_19 ec95076_6915_1_173

theorem ec95076_6915_1_193 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 364) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 364) ec95076_6915_1_31 (ec95076_6915_1_171 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 364) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 364) ec95076_6915_1_31 (ec95076_6915_1_171 q p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec95076_6915_1_31 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 364) ec95076_6915_1_31 (ec95076_6915_1_171 q p)

theorem ec95076_6915_1_195 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 964) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 964) ec95076_6915_1_32 (ec95076_6915_1_170 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 964) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 964) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 964) ec95076_6915_1_32 (ec95076_6915_1_170 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec95076_6915_1_32 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 964) ec95076_6915_1_32 (ec95076_6915_1_170 q p)

@[reducible] noncomputable def ec95076_6915_1_196 :
    Nat :=
  Nat.add ec95076_6915_1_121 ec95076_6915_1_168

theorem ec95076_6915_1_201 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 488) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 488) ec95076_6915_1_40 (ec95076_6915_1_197 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 488) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 488) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 488) ec95076_6915_1_40 (ec95076_6915_1_197 q p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec95076_6915_1_40 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 488) ec95076_6915_1_40 (ec95076_6915_1_197 q p)

theorem ec95076_6915_1_202 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 188) ec95076_6915_1_34 (ec95076_6915_1_198 q p) ec95076_6915_1_34 (ec95076_6915_1_198 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 188) ec95076_6915_1_34 (ec95076_6915_1_198 q p)

theorem ec95076_6915_1_203 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 488) ec95076_6915_1_40 (ec95076_6915_1_197 q p) ec95076_6915_1_40 (ec95076_6915_1_197 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 488) ec95076_6915_1_40 (ec95076_6915_1_197 q p)

theorem ec95076_6915_1_204 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 488) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 488) ec95076_6915_1_40 (ec95076_6915_1_197 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 488) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 488) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 488) ec95076_6915_1_40 (ec95076_6915_1_197 q p) d t :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 488) ec95076_6915_1_40 (ec95076_6915_1_197 q p)

theorem ec95076_6915_1_205 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 188) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 188) ec95076_6915_1_34 (ec95076_6915_1_198 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 188) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 188) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 188) ec95076_6915_1_34 (ec95076_6915_1_198 q p) d t :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 188) ec95076_6915_1_34 (ec95076_6915_1_198 q p)

theorem ec95076_6915_1_206 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 188) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 188) ec95076_6915_1_34 (ec95076_6915_1_198 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 188) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 188) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 188) ec95076_6915_1_34 (ec95076_6915_1_198 q p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec95076_6915_1_34 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 188) ec95076_6915_1_34 (ec95076_6915_1_198 q p)

theorem ec95076_6915_1_207 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 488) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 488) ec95076_6915_1_40 (ec95076_6915_1_197 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 488) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 488) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 488) ec95076_6915_1_40 (ec95076_6915_1_197 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec95076_6915_1_40 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 488) ec95076_6915_1_40 (ec95076_6915_1_197 q p)

theorem ec95076_6915_1_208 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 188) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 188) ec95076_6915_1_34 (ec95076_6915_1_198 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 188) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 188) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 188) ec95076_6915_1_34 (ec95076_6915_1_198 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec95076_6915_1_34 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 188) ec95076_6915_1_34 (ec95076_6915_1_198 q p)

@[reducible] noncomputable def ec95076_6915_1_210 :
    Nat :=
  Nat.add ec95076_6915_1_155 ec95076_6915_1_196

theorem ec95076_6915_1_211 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec95076_6915_1_13 ec95076_6915_1_156 ec95076_6915_1_2 ec95076_6915_1_78 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 12) ec95076_6915_1_13 ec95076_6915_1_156 ec95076_6915_1_2 ec95076_6915_1_122 ec95076_6915_1_78 ec95076_6915_1_164

theorem ec95076_6915_1_213 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20672) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20672) ec95076_6915_1_65 (ec95076_6915_1_212 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20672) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20672) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20672) ec95076_6915_1_65 (ec95076_6915_1_212 q p) d t :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 20672) ec95076_6915_1_65 (ec95076_6915_1_212 q p)

theorem ec95076_6915_1_214 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20672) ec95076_6915_1_65 (ec95076_6915_1_212 q p) ec95076_6915_1_65 (ec95076_6915_1_212 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 20672) ec95076_6915_1_65 (ec95076_6915_1_212 q p)

theorem ec95076_6915_1_215 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20672) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20672) ec95076_6915_1_65 (ec95076_6915_1_212 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20672) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20672) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20672) ec95076_6915_1_65 (ec95076_6915_1_212 q p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec95076_6915_1_65 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 20672) ec95076_6915_1_65 (ec95076_6915_1_212 q p)

theorem ec95076_6915_1_217 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20672) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20672) ec95076_6915_1_65 (ec95076_6915_1_212 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20672) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20672) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20672) ec95076_6915_1_65 (ec95076_6915_1_212 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec95076_6915_1_65 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 20672) ec95076_6915_1_65 (ec95076_6915_1_212 q p)

theorem ec95076_6915_1_218 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_6915_1_216 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_6915_1_216 q p) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_6915_1_216 q p) (Nat.add k l) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec95076_6915_1_216 q p)

theorem ec95076_6915_1_219 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_6915_1_216 q p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_6915_1_216 q p) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_6915_1_216 q p) (Nat.add k l) (Bool.or s t) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec95076_6915_1_216 q p)

theorem ec95076_6915_1_220 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_6915_1_216 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_6915_1_216 q p) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_6915_1_216 q p) (Nat.add k l) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec95076_6915_1_216 q p)

theorem ec95076_6915_1_221 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 364) ec95076_6915_1_31 (ec95076_6915_1_171 q p) ec95076_6915_1_18 (ec95076_6915_1_158 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_6915_1_178 q p ec95076_6915_1_18 (ec95076_6915_1_22 q p) (ec95076_6915_1_158 q p) (ec95076_6915_1_191 q p)

theorem ec95076_6915_1_222 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 964) ec95076_6915_1_32 (ec95076_6915_1_170 q p) ec95076_6915_1_20 (ec95076_6915_1_159 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_6915_1_190 q p ec95076_6915_1_20 (ec95076_6915_1_22 q p) (ec95076_6915_1_159 q p) (ec95076_6915_1_186 q p)

theorem ec95076_6915_1_223 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40004) ec95076_6915_1_39 (ec95076_6915_1_169 q p) ec95076_6915_1_19 (ec95076_6915_1_160 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_6915_1_185 q p ec95076_6915_1_19 (ec95076_6915_1_22 q p) (ec95076_6915_1_160 q p) (ec95076_6915_1_188 q p)

theorem ec95076_6915_1_224 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40004) ec95076_6915_1_19 ec95076_6915_1_173 ec95076_6915_1_0 ec95076_6915_1_83 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 40004) ec95076_6915_1_19 ec95076_6915_1_173 ec95076_6915_1_0 ec95076_6915_1_157 ec95076_6915_1_83 ec95076_6915_1_189

theorem ec95076_6915_1_225 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_6915_1_216 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec95076_6915_1_24) ec95076_6915_1_98 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_6915_1_216 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec95076_6915_1_24)) (Nat.mul n ec95076_6915_1_98) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec95076_6915_1_216 q p) ec95076_6915_1_24 ec95076_6915_1_98

theorem ec95076_6915_1_226 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 488) ec95076_6915_1_40 (ec95076_6915_1_197 q p) ec95076_6915_1_23 (ec95076_6915_1_161 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_6915_1_204 q p ec95076_6915_1_23 (ec95076_6915_1_132 q p) (ec95076_6915_1_161 q p) (ec95076_6915_1_203 q p)

theorem ec95076_6915_1_227 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 188) ec95076_6915_1_34 (ec95076_6915_1_198 q p) ec95076_6915_1_16 (ec95076_6915_1_163 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_6915_1_205 q p ec95076_6915_1_16 (ec95076_6915_1_130 q p) (ec95076_6915_1_163 q p) (ec95076_6915_1_202 q p)

theorem ec95076_6915_1_228 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40004) ec95076_6915_1_39 (ec95076_6915_1_169 q p) ec95076_6915_1_0 ec95076_6915_1_83 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_6915_1_185 q p ec95076_6915_1_0 (ec95076_6915_1_131 q p) ec95076_6915_1_83 (ec95076_6915_1_223 q p)

theorem ec95076_6915_1_229 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 364) ec95076_6915_1_31 (ec95076_6915_1_171 q p) ec95076_6915_1_5 ec95076_6915_1_88 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_6915_1_178 q p ec95076_6915_1_5 (ec95076_6915_1_130 q p) ec95076_6915_1_88 (ec95076_6915_1_221 q p)

theorem ec95076_6915_1_230 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 964) ec95076_6915_1_32 (ec95076_6915_1_170 q p) ec95076_6915_1_1 ec95076_6915_1_80 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_6915_1_190 q p ec95076_6915_1_1 (ec95076_6915_1_132 q p) ec95076_6915_1_80 (ec95076_6915_1_222 q p)

theorem ec95076_6915_1_231 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 488) ec95076_6915_1_40 (ec95076_6915_1_197 q p) ec95076_6915_1_4 ec95076_6915_1_81 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_6915_1_204 q p ec95076_6915_1_4 (ec95076_6915_1_139 q p) ec95076_6915_1_81 (ec95076_6915_1_226 q p)

theorem ec95076_6915_1_232 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 188) ec95076_6915_1_34 (ec95076_6915_1_198 q p) ec95076_6915_1_7 (ec95076_6915_1_152 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_6915_1_205 q p ec95076_6915_1_7 ec95076_6915_1_24 (ec95076_6915_1_152 q p) (ec95076_6915_1_227 q p)

theorem ec95076_6915_1_233 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20672) ec95076_6915_1_65 (ec95076_6915_1_212 q p) ec95076_6915_1_38 (ec95076_6915_1_199 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_6915_1_213 q p ec95076_6915_1_38 (ec95076_6915_1_175 q p) (ec95076_6915_1_199 q p) (ec95076_6915_1_214 q p)

theorem ec95076_6915_1_234 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20672) ec95076_6915_1_65 (ec95076_6915_1_212 q p) ec95076_6915_1_15 (ec95076_6915_1_162 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_6915_1_213 q p ec95076_6915_1_15 (ec95076_6915_1_139 q p) (ec95076_6915_1_162 q p) (ec95076_6915_1_233 q p)

theorem ec95076_6915_1_235 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20672) ec95076_6915_1_65 (ec95076_6915_1_212 q p) ec95076_6915_1_3 (ec95076_6915_1_153 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_6915_1_213 q p ec95076_6915_1_3 ec95076_6915_1_24 (ec95076_6915_1_153 q p) (ec95076_6915_1_234 q p)

theorem ec95076_6915_1_236 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20672) ec95076_6915_1_65 (ec95076_6915_1_212 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec95076_6915_1_24) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec95076_6915_1_65 ec95076_6915_1_3) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_6915_1_217 q p ec95076_6915_1_3 ec95076_6915_1_24 (ec95076_6915_1_153 q p) (ec95076_6915_1_234 q p)

theorem ec95076_6915_1_237 :
    @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec95076_6915_1_122 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 12) ec95076_6915_1_13 ec95076_6915_1_156 (Nat.add ec95076_6915_1_92 ec95076_6915_1_123) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec95076_6915_1_122 (nat_lit 0) (ec95076_6915_1_25 ec95076_6915_1_2) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec95076_6915_1_166) (ec95076_6915_1_165 ec95076_6915_1_2 ec95076_6915_1_122 ec95076_6915_1_78 ec95076_6915_1_164) (nat_lit 0) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec95076_6915_1_166 ec95076_6915_1_92 ec95076_6915_1_123 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec95076_6915_1_166 ec95076_6915_1_66 Bool.true (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec95076_6915_1_166 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec95076_6915_1_24 (nat_lit 0) ec95076_6915_1_33 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec95076_6915_1_166) (ec95076_6915_1_167 (nat_lit 1) ec95076_6915_1_24 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) ec95076_6915_1_211) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec95076_6915_1_166 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec95076_6915_1_24) ec95076_6915_1_122 ec95076_6915_1_67 ec95076_6915_1_61 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec95076_6915_1_166 ec95076_6915_1_24 ec95076_6915_1_36 (nat_lit 2) (ec95076_6915_1_165 (nat_lit 1) ec95076_6915_1_24 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) ec95076_6915_1_211)) (ec95076_6915_1_167 ec95076_6915_1_2 ec95076_6915_1_122 ec95076_6915_1_78 ec95076_6915_1_164) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec95076_6915_1_122 ec95076_6915_1_24 Bool.false (nat_lit 2) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 2)))))

theorem ec95076_6915_1_238 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LE.le Real Real.instLE ec95076_6915_1_24 (ec95076_6915_1_22 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_6915_1_30 (ec95076_6915_1_50 q p) (ec95076_6915_1_22 q p) (ec95076_6915_1_30 ec95076_6915_1_129 (ec95076_6915_1_50 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe ec95076_6915_1_129 ec95076_6915_1_24 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec95076_6915_1_129 ec95076_6915_1_24 Bool.false (nat_lit 1) (nat_lit 0) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.logTwo)) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.true ec95076_6915_1_122 (ec95076_6915_1_26 q p) (ec95076_6915_1_90 q p) ec95076_6915_1_237)) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.true (ec95076_6915_1_26 q p) (ec95076_6915_1_6 q p) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.k_le q p) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec95076_6915_1_122 (ec95076_6915_1_26 q p) ec95076_6915_1_237 (ec95076_6915_1_90 q p)))

theorem ec95076_6915_1_239 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_6915_1_216 q p) ec95076_6915_1_154 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_6915_1_216 q p) (Nat.add ec95076_6915_1_147 ec95076_6915_1_154) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_6915_1_219 q p ec95076_6915_1_147 ec95076_6915_1_154 Bool.false Bool.false (ec95076_6915_1_218 q p (ec95076_6915_1_141 q p) ec95076_6915_1_60 ec95076_6915_1_85 ec95076_6915_1_111 (ec95076_6915_1_217 q p (nat_lit 1) (ec95076_6915_1_141 q p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20672)) (ec95076_6915_1_235 q p)) (ec95076_6915_1_225 q p (nat_lit 45) (ec95076_6915_1_236 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 188) ec95076_6915_1_34 (ec95076_6915_1_198 q p) (Nat.add ec95076_6915_1_146 ec95076_6915_1_134) (ec95076_6915_1_141 q p) ec95076_6915_1_60 (ec95076_6915_1_42 (nat_lit 1)) ec95076_6915_1_103 (ec95076_6915_1_206 q p (nat_lit 1) (ec95076_6915_1_141 q p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 188)) (ec95076_6915_1_232 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec95076_6915_1_209 q p) ec95076_6915_1_51 ec95076_6915_1_103 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec95076_6915_1_209 q p) ec95076_6915_1_24 ec95076_6915_1_86 (nat_lit 45) (ec95076_6915_1_206 q p ec95076_6915_1_7 ec95076_6915_1_24 (ec95076_6915_1_152 q p) (ec95076_6915_1_227 q p)))) (nat_lit 0) (@Eq.refl Bool Bool.true) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec95076_6915_1_209 q p) ec95076_6915_1_146 ec95076_6915_1_134 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec95076_6915_1_209 q p) ec95076_6915_1_51 (ec95076_6915_1_130 q p) ec95076_6915_1_106 ec95076_6915_1_99 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec95076_6915_1_209 q p) ec95076_6915_1_24 ec95076_6915_1_75 (nat_lit 45) (ec95076_6915_1_208 q p ec95076_6915_1_7 ec95076_6915_1_24 (ec95076_6915_1_152 q p) (ec95076_6915_1_227 q p))) (ec95076_6915_1_206 q p ec95076_6915_1_16 (ec95076_6915_1_130 q p) (ec95076_6915_1_163 q p) (ec95076_6915_1_202 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 364) ec95076_6915_1_31 (ec95076_6915_1_171 q p) (Nat.add ec95076_6915_1_143 ec95076_6915_1_150) ec95076_6915_1_51 (ec95076_6915_1_130 q p) (Nat.mul (nat_lit 45) ec95076_6915_1_57) (ec95076_6915_1_44 ec95076_6915_1_5) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec95076_6915_1_182 q p) ec95076_6915_1_24 ec95076_6915_1_57 (nat_lit 45) (ec95076_6915_1_193 q p (nat_lit 1) ec95076_6915_1_24 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 364)) (ec95076_6915_1_229 q p))) (ec95076_6915_1_176 q p ec95076_6915_1_5 (ec95076_6915_1_130 q p) ec95076_6915_1_88 (ec95076_6915_1_221 q p)) (nat_lit 0) (@Eq.refl Bool Bool.true) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec95076_6915_1_182 q p) ec95076_6915_1_143 ec95076_6915_1_150 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec95076_6915_1_182 q p) ec95076_6915_1_135 Bool.false (nat_lit 44) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec95076_6915_1_182 q p) ec95076_6915_1_24 (ec95076_6915_1_22 q p) ec95076_6915_1_62 ec95076_6915_1_107 (ec95076_6915_1_176 q p (nat_lit 1) ec95076_6915_1_24 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 364)) (ec95076_6915_1_229 q p)) (ec95076_6915_1_193 q p ec95076_6915_1_18 (ec95076_6915_1_22 q p) (ec95076_6915_1_158 q p) (ec95076_6915_1_191 q p)) (ec95076_6915_1_238 q p))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec95076_6915_1_182 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 45) (ec95076_6915_1_22 q p)) (ec95076_6915_1_130 q p) ec95076_6915_1_117 ec95076_6915_1_79 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec95076_6915_1_182 q p) (ec95076_6915_1_22 q p) ec95076_6915_1_96 (nat_lit 45) (ec95076_6915_1_176 q p ec95076_6915_1_18 (ec95076_6915_1_22 q p) (ec95076_6915_1_158 q p) (ec95076_6915_1_191 q p))) (ec95076_6915_1_193 q p ec95076_6915_1_5 (ec95076_6915_1_130 q p) ec95076_6915_1_88 (ec95076_6915_1_221 q p)) (ec95076_6915_1_14 q p ec95076_6915_1_12 (@Eq.refl Bool Bool.true)).2.2.1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec95076_6915_1_209 q p) (ec95076_6915_1_141 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec95076_6915_1_130 q p)) ec95076_6915_1_59 ec95076_6915_1_95 (ec95076_6915_1_208 q p (nat_lit 1) (ec95076_6915_1_141 q p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 188)) (ec95076_6915_1_232 q p)) (ec95076_6915_1_208 q p ec95076_6915_1_16 (ec95076_6915_1_130 q p) (ec95076_6915_1_163 q p) (ec95076_6915_1_202 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.inv_rules Bool.true (ec95076_6915_1_128 q p)).1))))

theorem ec95076_6915_1_240 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_6915_1_216 q p) (Nat.add ec95076_6915_1_147 ec95076_6915_1_154) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_6915_1_239 q p (ec95076_6915_1_218 q p (ec95076_6915_1_139 q p) ec95076_6915_1_69 ec95076_6915_1_109 ec95076_6915_1_115 (ec95076_6915_1_217 q p ec95076_6915_1_15 (ec95076_6915_1_139 q p) (ec95076_6915_1_162 q p) (ec95076_6915_1_233 q p)) (ec95076_6915_1_225 q p (nat_lit 120) (ec95076_6915_1_236 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 488) ec95076_6915_1_40 (ec95076_6915_1_197 q p) (Nat.add ec95076_6915_1_142 ec95076_6915_1_140) (ec95076_6915_1_139 q p) ec95076_6915_1_69 (ec95076_6915_1_41 ec95076_6915_1_4) ec95076_6915_1_82 (ec95076_6915_1_201 q p ec95076_6915_1_4 (ec95076_6915_1_139 q p) ec95076_6915_1_81 (ec95076_6915_1_226 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec95076_6915_1_200 q p) ec95076_6915_1_46 ec95076_6915_1_82 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec95076_6915_1_200 q p) ec95076_6915_1_24 ec95076_6915_1_56 (nat_lit 120) (ec95076_6915_1_201 q p (nat_lit 1) ec95076_6915_1_24 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 488)) (ec95076_6915_1_231 q p)))) (nat_lit 0) (@Eq.refl Bool Bool.true) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec95076_6915_1_200 q p) ec95076_6915_1_142 ec95076_6915_1_140 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec95076_6915_1_200 q p) ec95076_6915_1_46 (ec95076_6915_1_132 q p) ec95076_6915_1_87 ec95076_6915_1_100 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec95076_6915_1_200 q p) ec95076_6915_1_24 ec95076_6915_1_64 (nat_lit 120) (ec95076_6915_1_207 q p (nat_lit 1) ec95076_6915_1_24 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 488)) (ec95076_6915_1_231 q p))) (ec95076_6915_1_201 q p ec95076_6915_1_23 (ec95076_6915_1_132 q p) (ec95076_6915_1_161 q p) (ec95076_6915_1_203 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 964) ec95076_6915_1_32 (ec95076_6915_1_170 q p) (Nat.add ec95076_6915_1_144 ec95076_6915_1_148) ec95076_6915_1_46 (ec95076_6915_1_132 q p) (Nat.mul (nat_lit 120) ec95076_6915_1_71) (ec95076_6915_1_43 ec95076_6915_1_1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec95076_6915_1_194 q p) ec95076_6915_1_24 ec95076_6915_1_71 (nat_lit 120) (ec95076_6915_1_180 q p (nat_lit 1) ec95076_6915_1_24 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 964)) (ec95076_6915_1_230 q p))) (ec95076_6915_1_195 q p ec95076_6915_1_1 (ec95076_6915_1_132 q p) ec95076_6915_1_80 (ec95076_6915_1_222 q p)) (nat_lit 0) (@Eq.refl Bool Bool.true) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec95076_6915_1_194 q p) ec95076_6915_1_144 ec95076_6915_1_148 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec95076_6915_1_194 q p) ec95076_6915_1_136 Bool.false (nat_lit 119) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec95076_6915_1_194 q p) ec95076_6915_1_24 (ec95076_6915_1_22 q p) ec95076_6915_1_68 ec95076_6915_1_102 (ec95076_6915_1_195 q p (nat_lit 1) ec95076_6915_1_24 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 964)) (ec95076_6915_1_230 q p)) (ec95076_6915_1_180 q p ec95076_6915_1_20 (ec95076_6915_1_22 q p) (ec95076_6915_1_159 q p) (ec95076_6915_1_186 q p)) (ec95076_6915_1_238 q p))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec95076_6915_1_194 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 120) (ec95076_6915_1_22 q p)) (ec95076_6915_1_132 q p) ec95076_6915_1_110 ec95076_6915_1_84 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec95076_6915_1_194 q p) (ec95076_6915_1_22 q p) ec95076_6915_1_104 (nat_lit 120) (ec95076_6915_1_195 q p ec95076_6915_1_20 (ec95076_6915_1_22 q p) (ec95076_6915_1_159 q p) (ec95076_6915_1_186 q p))) (ec95076_6915_1_180 q p ec95076_6915_1_1 (ec95076_6915_1_132 q p) ec95076_6915_1_80 (ec95076_6915_1_222 q p)) (ec95076_6915_1_14 q p ec95076_6915_1_11 (@Eq.refl Bool Bool.true)).2.2.1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec95076_6915_1_200 q p) (ec95076_6915_1_139 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec95076_6915_1_132 q p)) ec95076_6915_1_77 ec95076_6915_1_97 (ec95076_6915_1_207 q p ec95076_6915_1_4 (ec95076_6915_1_139 q p) ec95076_6915_1_81 (ec95076_6915_1_226 q p)) (ec95076_6915_1_207 q p ec95076_6915_1_23 (ec95076_6915_1_132 q p) (ec95076_6915_1_161 q p) (ec95076_6915_1_203 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.inv_rules Bool.true (ec95076_6915_1_126 q p)).1))))

theorem ec95076_6915_1_241 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_6915_1_216 q p) ec95076_6915_1_210 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_6915_1_216 q p) (Nat.add ec95076_6915_1_181 ec95076_6915_1_210) (Bool.or Bool.false Bool.true) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_6915_1_219 q p ec95076_6915_1_181 ec95076_6915_1_210 Bool.false Bool.true (ec95076_6915_1_240 q p)

theorem ec95076_6915_1_242 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40004) ec95076_6915_1_39 (ec95076_6915_1_169 q p) ec95076_6915_1_0 ec95076_6915_1_83 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_6915_1_228 q p

theorem ec95076_6915_1_244 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_6915_1_216 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_6915_1_216 q p) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_6915_1_216 q p) (Nat.add k l) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_6915_1_220 q p

theorem ec95076_6915_1_246 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40004) ec95076_6915_1_39 (ec95076_6915_1_169 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40004) ec95076_6915_1_39 (ec95076_6915_1_169 q p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec95076_6915_1_39 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_6915_1_187 q p

theorem ec95076_6915_1_250 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40004) ec95076_6915_1_39 (ec95076_6915_1_169 q p) ec95076_6915_1_19 (ec95076_6915_1_160 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_6915_1_223 q p

theorem ec95076_6915_1_252 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec95076_6915_1_6 q p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec95076_6915_1_6 q p) ec95076_6915_1_17)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec95076_6915_1_6 q p) ec95076_6915_1_17)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec95076_6915_1_17 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec95076_6915_1_6 q p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec95076_6915_1_6 q p) → @LE.le Real Real.instLE (ec95076_6915_1_6 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec95076_6915_1_6 q p) ec95076_6915_1_17) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_6915_1_108 q p

theorem ec95076_6915_1_253 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_6915_1_216 q p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_6915_1_216 q p) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_6915_1_216 q p) (Nat.add k l) (Bool.or s t) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_6915_1_219 q p

theorem ec95076_6915_1_254 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20672) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20672) ec95076_6915_1_65 (ec95076_6915_1_212 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20672) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20672) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20672) ec95076_6915_1_65 (ec95076_6915_1_212 q p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec95076_6915_1_65 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_6915_1_215 q p

theorem ec95076_6915_1_257 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40004) ec95076_6915_1_39 (ec95076_6915_1_169 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40004) ec95076_6915_1_39 (ec95076_6915_1_169 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec95076_6915_1_39 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_6915_1_177 q p

theorem ec95076_6915_1_258 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40004) ec95076_6915_1_39 (ec95076_6915_1_169 q p) ec95076_6915_1_39 (ec95076_6915_1_169 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_6915_1_188 q p

theorem ec95076_6915_1_261 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20672) ec95076_6915_1_65 (ec95076_6915_1_212 q p) ec95076_6915_1_65 (ec95076_6915_1_212 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_6915_1_214 q p

theorem ec95076_6915_1_264 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), Not (@LE.le Real (@Preorder.toLE Real Real.instPreorder) (ec95076_6915_1_172 q p) (ec95076_6915_1_127 q p)) → @LT.lt Real Real.instLT (ec95076_6915_1_243 q p) (ec95076_6915_1_172 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Not (@LE.le Real (@Preorder.toLE Real Real.instPreorder) (ec95076_6915_1_172 q p) (ec95076_6915_1_127 q p))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe (ec95076_6915_1_172 q p) (ec95076_6915_1_243 q p) h

@[reducible] noncomputable def ec95076_7715_1_297 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec95076_7715_1_281

@[reducible] noncomputable def ec95076_7715_1_298 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec95076_7715_1_281

@[reducible] noncomputable def ec95076_7715_1_302 :
    Nat :=
  ec95076_7715_1_298 (nat_lit 1)

@[reducible] noncomputable def ec95076_7715_1_315 :
    Nat :=
  ec95076_7715_1_297 (nat_lit 1)

@[reducible] noncomputable def ec95076_7715_1_324 :
    Nat :=
  ec95076_7715_1_297 ec95076_7715_1_12

@[reducible] noncomputable def ec95076_7715_1_326 :
    Nat :=
  ec95076_7715_1_298 ec95076_7715_1_12

@[reducible] noncomputable def ec95076_7715_1_328 :
    Nat :=
  Nat.mul (nat_lit 18446744073709551616) ec95076_7715_1_302

@[reducible] noncomputable def ec95076_7715_1_330 :
    Nat :=
  Nat.add (nat_lit 0) ec95076_7715_1_315

@[reducible] noncomputable def ec95076_7715_1_340 :
    Nat :=
  ec95076_7715_1_297 ec95076_7715_1_34

@[reducible] noncomputable def ec95076_7715_1_341 :
    Nat :=
  ec95076_7715_1_298 ec95076_7715_1_34

@[reducible] noncomputable def ec95076_7715_1_354 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 170141183460469231731687303715884105726)) ec95076_7715_1_330

@[reducible] noncomputable def ec95076_7715_1_355 :
    Nat :=
  Nat.mul (nat_lit 18446744073709551616) ec95076_7715_1_341

@[reducible] noncomputable def ec95076_7715_1_357 :
    Nat :=
  ec95076_7715_1_298 ec95076_7715_1_80

@[reducible] noncomputable def ec95076_7715_1_359 :
    Nat :=
  ec95076_7715_1_297 ec95076_7715_1_80

@[reducible] noncomputable def ec95076_7715_1_376 :
    Nat :=
  ec95076_7715_1_297 ec95076_7715_1_129

@[reducible] noncomputable def ec95076_7715_1_377 :
    Nat :=
  ec95076_7715_1_298 ec95076_7715_1_129

@[reducible] noncomputable def ec95076_7715_1_389 :
    Nat :=
  ec95076_7715_1_298 ec95076_7715_1_212

@[reducible] noncomputable def ec95076_7715_1_401 :
    Nat :=
  Nat.mul (nat_lit 4) ec95076_7715_1_377

@[reducible] noncomputable def ec95076_7715_1_403 :
    Nat :=
  ec95076_7715_1_297 ec95076_7715_1_212

@[reducible] noncomputable def ec95076_7715_1_411 :
    Nat :=
  ec95076_7715_1_298 ec95076_7715_1_256

@[reducible] noncomputable def ec95076_7715_1_417 :
    Nat :=
  ec95076_7715_1_297 ec95076_7715_1_256

@[reducible] noncomputable def ec95076_7715_1_421 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec95076_7715_1_413

@[reducible] noncomputable def ec95076_7715_1_465 :
    Nat :=
  ec95076_7715_1_421 ec95076_7715_1_92

@[reducible] noncomputable def ec95076_7715_1_486 :
    Nat :=
  Nat.add ec95076_7715_1_355 ec95076_7715_1_315

@[reducible] noncomputable def ec95076_7715_1_492 :
    Nat :=
  Nat.add ec95076_7715_1_324 ec95076_7715_1_340

@[reducible] noncomputable def ec95076_7715_1_513 :
    Nat :=
  Nat.add ec95076_7715_1_328 ec95076_7715_1_403

@[reducible] noncomputable def ec95076_7715_1_520 :
    Nat :=
  Nat.add ec95076_7715_1_359 ec95076_7715_1_376

@[reducible] noncomputable def ec95076_7715_1_530 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 9223372036854775807)) ec95076_7715_1_513

@[reducible] noncomputable def ec95076_7715_1_554 :
    Nat :=
  Nat.add ec95076_7715_1_401 ec95076_7715_1_403

@[reducible] noncomputable def ec95076_7715_1_562 :
    Nat :=
  Nat.add ec95076_7715_1_389 ec95076_7715_1_417

@[reducible] noncomputable def ec95076_7715_1_575 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 4611686018427387903)) ec95076_7715_1_554

@[reducible] noncomputable def ec95076_7715_1_601 :
    Nat :=
  ec95076_7715_1_0 ec95076_7715_1_562

@[reducible] noncomputable def ec95076_7715_1_634 :
    Nat :=
  Nat.add ec95076_7715_1_326 ec95076_7715_1_520

@[reducible] noncomputable def ec95076_7715_1_637 :
    Nat :=
  Nat.add ec95076_7715_1_411 ec95076_7715_1_492

@[reducible] noncomputable def ec95076_7715_1_642 :
    Nat :=
  ec95076_7715_1_0 ec95076_7715_1_634

@[reducible] noncomputable def ec95076_7715_1_645 :
    Nat :=
  ec95076_7715_1_0 ec95076_7715_1_637

@[reducible] noncomputable def ec95076_7715_1_673 :
    Nat :=
  Nat.add ec95076_7715_1_354 ec95076_7715_1_601

@[reducible] noncomputable def ec95076_7715_1_708 :
    Nat :=
  Nat.add ec95076_7715_1_530 ec95076_7715_1_575

@[reducible] noncomputable def ec95076_7715_1_725 :
    Nat :=
  Nat.add ec95076_7715_1_486 ec95076_7715_1_673

@[reducible] noncomputable def ec95076_7715_1_738 :
    Nat :=
  Nat.add ec95076_7715_1_645 ec95076_7715_1_642

@[reducible] noncomputable def ec95076_7715_1_818 :
    Nat :=
  Nat.add ec95076_7715_1_738 ec95076_7715_1_708

theorem ec95076_7715_1_881 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 789776) ec95076_7715_1_413 (ec95076_7715_1_879 q p P) ec95076_7715_1_413 (ec95076_7715_1_879 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 789776) ec95076_7715_1_413 (ec95076_7715_1_879 q p P)

theorem ec95076_7715_1_883 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 789776) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 789776) ec95076_7715_1_413 (ec95076_7715_1_879 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 789776) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 789776) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 789776) ec95076_7715_1_413 (ec95076_7715_1_879 q p P) d t :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 789776) ec95076_7715_1_413 (ec95076_7715_1_879 q p P)

theorem ec95076_7715_1_900 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680564733841876927369471072632565661696) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680564733841876927369471072632565661696) ec95076_7715_1_281 (ec95076_7715_1_899 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680564733841876927369471072632565661696) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680564733841876927369471072632565661696) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680564733841876927369471072632565661696) ec95076_7715_1_281 (ec95076_7715_1_899 q p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec95076_7715_1_281 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 680564733841876927369471072632565661696) ec95076_7715_1_281 (ec95076_7715_1_899 q p P)

theorem ec95076_7715_1_901 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680564733841876927369471072632565661696) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680564733841876927369471072632565661696) ec95076_7715_1_281 (ec95076_7715_1_899 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680564733841876927369471072632565661696) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680564733841876927369471072632565661696) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680564733841876927369471072632565661696) ec95076_7715_1_281 (ec95076_7715_1_899 q p P)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec95076_7715_1_281 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 680564733841876927369471072632565661696) ec95076_7715_1_281 (ec95076_7715_1_899 q p P)

theorem ec95076_7715_1_902 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680564733841876927369471072632565661696) ec95076_7715_1_281 (ec95076_7715_1_899 q p P) ec95076_7715_1_281 (ec95076_7715_1_899 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 680564733841876927369471072632565661696) ec95076_7715_1_281 (ec95076_7715_1_899 q p P)

theorem ec95076_7715_1_904 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680564733841876927369471072632565661696) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680564733841876927369471072632565661696) ec95076_7715_1_281 (ec95076_7715_1_899 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680564733841876927369471072632565661696) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680564733841876927369471072632565661696) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680564733841876927369471072632565661696) ec95076_7715_1_281 (ec95076_7715_1_899 q p P) d t :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 680564733841876927369471072632565661696) ec95076_7715_1_281 (ec95076_7715_1_899 q p P)

theorem ec95076_7715_1_905 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_7715_1_903 q p P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_7715_1_903 q p P) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_7715_1_903 q p P) (Nat.add k l) (Bool.or s t) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec95076_7715_1_903 q p P)

theorem ec95076_7715_1_906 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_7715_1_903 q p P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_7715_1_903 q p P) (Nat.mul (Nat.succ n) k) s :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec95076_7715_1_903 q p P)

theorem ec95076_7715_1_908 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_7715_1_903 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_7715_1_903 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec95076_7715_1_903 q p P)

theorem ec95076_7715_1_910 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_7715_1_903 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_7715_1_903 q p P) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_7715_1_903 q p P) (Nat.add k l) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec95076_7715_1_903 q p P)

theorem ec95076_7715_1_944 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 789776) ec95076_7715_1_413 (ec95076_7715_1_879 q p P) ec95076_7715_1_387 (ec95076_7715_1_876 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_7715_1_883 q p P ec95076_7715_1_387 ec95076_7715_1_31 (ec95076_7715_1_876 q p P) (ec95076_7715_1_881 q p P)

theorem ec95076_7715_1_946 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680564733841876927369471072632565661696) ec95076_7715_1_281 (ec95076_7715_1_899 q p P) ec95076_7715_1_256 (ec95076_7715_1_874 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_7715_1_904 q p P ec95076_7715_1_256 (ec95076_7715_1_823 q p P) (ec95076_7715_1_874 q p P) (ec95076_7715_1_902 q p P)

theorem ec95076_7715_1_951 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 789776) ec95076_7715_1_413 (ec95076_7715_1_879 q p P) ec95076_7715_1_375 (ec95076_7715_1_873 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_7715_1_883 q p P ec95076_7715_1_375 (ec95076_7715_1_57 q p) (ec95076_7715_1_873 q p P) (ec95076_7715_1_944 q p P)

theorem ec95076_7715_1_953 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680564733841876927369471072632565661696) ec95076_7715_1_281 (ec95076_7715_1_899 q p P) ec95076_7715_1_212 (ec95076_7715_1_863 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_7715_1_904 q p P ec95076_7715_1_212 (ec95076_7715_1_747 q p P) (ec95076_7715_1_863 q p P) (ec95076_7715_1_946 q p P)

theorem ec95076_7715_1_954 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680564733841876927369471072632565661696) ec95076_7715_1_281 (ec95076_7715_1_899 q p P)) (ec95076_7715_1_747 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec95076_7715_1_281 ec95076_7715_1_212) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_7715_1_901 q p P ec95076_7715_1_212 (ec95076_7715_1_747 q p P) (ec95076_7715_1_863 q p P) (ec95076_7715_1_946 q p P)

theorem ec95076_7715_1_955 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 789776) ec95076_7715_1_413 (ec95076_7715_1_879 q p P) ec95076_7715_1_362 (ec95076_7715_1_868 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_7715_1_883 q p P ec95076_7715_1_362 ec95076_7715_1_30 (ec95076_7715_1_868 q p P) (ec95076_7715_1_951 q p P)

theorem ec95076_7715_1_958 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680564733841876927369471072632565661696) ec95076_7715_1_281 (ec95076_7715_1_899 q p P) ec95076_7715_1_129 (ec95076_7715_1_834 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_7715_1_904 q p P ec95076_7715_1_129 (ec95076_7715_1_775 q p P) (ec95076_7715_1_834 q p P) (ec95076_7715_1_953 q p P)

theorem ec95076_7715_1_959 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 789776) ec95076_7715_1_413 (ec95076_7715_1_879 q p P) ec95076_7715_1_345 (ec95076_7715_1_861 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_7715_1_883 q p P ec95076_7715_1_345 (ec95076_7715_1_731 q p P) (ec95076_7715_1_861 q p P) (ec95076_7715_1_955 q p P)

theorem ec95076_7715_1_961 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680564733841876927369471072632565661696) ec95076_7715_1_281 (ec95076_7715_1_899 q p P) ec95076_7715_1_80 (ec95076_7715_1_825 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_7715_1_904 q p P ec95076_7715_1_80 (ec95076_7715_1_496 P) (ec95076_7715_1_825 q p P) (ec95076_7715_1_958 q p P)

theorem ec95076_7715_1_962 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 789776) ec95076_7715_1_413 (ec95076_7715_1_879 q p P) ec95076_7715_1_325 (ec95076_7715_1_859 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_7715_1_883 q p P ec95076_7715_1_325 ec95076_7715_1_29 (ec95076_7715_1_859 q p P) (ec95076_7715_1_959 q p P)

theorem ec95076_7715_1_963 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680564733841876927369471072632565661696) ec95076_7715_1_281 (ec95076_7715_1_899 q p P) ec95076_7715_1_34 (ec95076_7715_1_816 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_7715_1_904 q p P ec95076_7715_1_34 (ec95076_7715_1_356 q p) (ec95076_7715_1_816 q p P) (ec95076_7715_1_961 q p P)

theorem ec95076_7715_1_964 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 789776) ec95076_7715_1_413 (ec95076_7715_1_879 q p P) ec95076_7715_1_311 (ec95076_7715_1_856 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_7715_1_883 q p P ec95076_7715_1_311 (ec95076_7715_1_352 q p) (ec95076_7715_1_856 q p P) (ec95076_7715_1_962 q p P)

theorem ec95076_7715_1_966 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680564733841876927369471072632565661696) ec95076_7715_1_281 (ec95076_7715_1_899 q p P) ec95076_7715_1_12 ec95076_7715_1_187 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_7715_1_904 q p P ec95076_7715_1_12 (ec95076_7715_1_811 q p P) ec95076_7715_1_187 (ec95076_7715_1_963 q p P)

theorem ec95076_7715_1_973 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 789776) ec95076_7715_1_413 (ec95076_7715_1_879 q p P) ec95076_7715_1_282 (ec95076_7715_1_853 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_7715_1_883 q p P ec95076_7715_1_282 ec95076_7715_1_32 (ec95076_7715_1_853 q p P) (ec95076_7715_1_964 q p P)

theorem ec95076_7715_1_978 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680564733841876927369471072632565661696) ec95076_7715_1_281 (ec95076_7715_1_899 q p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec95076_7715_1_66) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec95076_7715_1_281 (nat_lit 1)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_7715_1_900 q p P (nat_lit 1) ec95076_7715_1_66 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680564733841876927369471072632565661696)) (ec95076_7715_1_966 q p P)

theorem ec95076_7715_1_979 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680564733841876927369471072632565661696) ec95076_7715_1_281 (ec95076_7715_1_899 q p P)) ec95076_7715_1_66 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec95076_7715_1_281 (nat_lit 1)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_7715_1_901 q p P (nat_lit 1) ec95076_7715_1_66 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680564733841876927369471072632565661696)) (ec95076_7715_1_966 q p P)

theorem ec95076_7715_1_990 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 789776) ec95076_7715_1_413 (ec95076_7715_1_879 q p P) ec95076_7715_1_232 (ec95076_7715_1_815 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_7715_1_883 q p P ec95076_7715_1_232 (ec95076_7715_1_750 q p P) (ec95076_7715_1_815 q p P) (ec95076_7715_1_973 q p P)

theorem ec95076_7715_1_992 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_7715_1_903 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18446744073709551616) ec95076_7715_1_66)) (Nat.mul (nat_lit 18446744073709551616) ec95076_7715_1_302) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_7715_1_908 q p P ec95076_7715_1_66 ec95076_7715_1_302 (nat_lit 18446744073709551616) (ec95076_7715_1_978 q p P)

theorem ec95076_7715_1_1001 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec95076_7715_1_66 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_7715_1_903 q p P) (Nat.add (nat_lit 0) ec95076_7715_1_315) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_7715_1_910 q p P OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec95076_7715_1_66 (nat_lit 0) ec95076_7715_1_315 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec95076_7715_1_903 q p P)) (ec95076_7715_1_979 q p P)

theorem ec95076_7715_1_1002 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_7715_1_903 q p P) (Nat.add (nat_lit 0) ec95076_7715_1_315) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_7715_1_1001 q p P OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule

theorem ec95076_7715_1_1003 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_7715_1_903 q p P) (ec95076_7715_1_747 q p P) ec95076_7715_1_403 → @LT.lt Real Real.instLT ec95076_7715_1_101 (ec95076_7715_1_747 q p P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_7715_1_903 q p P) (Nat.add ec95076_7715_1_328 ec95076_7715_1_403) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_7715_1_910 q p P ec95076_7715_1_101 (ec95076_7715_1_747 q p P) ec95076_7715_1_328 ec95076_7715_1_403 (ec95076_7715_1_992 q p P)

theorem ec95076_7715_1_1007 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @LT.lt Real Real.instLT (ec95076_7715_1_777 q p P) (ec95076_7715_1_747 q p P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_7715_1_903 q p P) (Nat.add ec95076_7715_1_401 ec95076_7715_1_403) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_7715_1_910 q p P (ec95076_7715_1_777 q p P) (ec95076_7715_1_747 q p P) ec95076_7715_1_401 ec95076_7715_1_403 (ec95076_7715_1_908 q p P (ec95076_7715_1_775 q p P) ec95076_7715_1_377 (nat_lit 4) (ec95076_7715_1_900 q p P ec95076_7715_1_129 (ec95076_7715_1_775 q p P) (ec95076_7715_1_834 q p P) (ec95076_7715_1_953 q p P))) (ec95076_7715_1_954 q p P)

theorem ec95076_7715_1_1012 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_7715_1_903 q p P) (Nat.mul (Nat.succ (nat_lit 170141183460469231731687303715884105726)) ec95076_7715_1_330) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_7715_1_906 q p P ec95076_7715_1_330 Bool.true (nat_lit 170141183460469231731687303715884105726) (ec95076_7715_1_1002 q p P)

theorem ec95076_7715_1_1020 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 680564733841876927369471072632565661696) ec95076_7715_1_281 (Nat.add (Nat.add ec95076_7715_1_725 ec95076_7715_1_818) (Nat.mul (Nat.succ n) (Nat.add (Nat.mul (nat_lit 4) ec95076_7715_1_357) ec95076_7715_1_403)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680564733841876927369471072632565661696) ec95076_7715_1_281 (ec95076_7715_1_899 q p P)) (Nat.add ec95076_7715_1_725 ec95076_7715_1_818) s → @LE.le Real Real.instLE (ec95076_7715_1_747 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec95076_7715_1_496 P)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 680564733841876927369471072632565661696) ec95076_7715_1_281 (ec95076_7715_1_899 q p P) (Nat.add ec95076_7715_1_725 ec95076_7715_1_818) (ec95076_7715_1_747 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec95076_7715_1_496 P)) ec95076_7715_1_403 (Nat.mul (nat_lit 4) ec95076_7715_1_357) (ec95076_7715_1_954 q p P) (ec95076_7715_1_908 q p P (ec95076_7715_1_496 P) ec95076_7715_1_357 (nat_lit 4) (ec95076_7715_1_900 q p P ec95076_7715_1_80 (ec95076_7715_1_496 P) (ec95076_7715_1_825 q p P) (ec95076_7715_1_958 q p P)))

theorem ec95076_7715_1_1021 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 680564733841876927369471072632565661696) ec95076_7715_1_281 (Nat.add (Nat.add ec95076_7715_1_725 ec95076_7715_1_818) (Nat.mul (Nat.succ (nat_lit 4611686018427387903)) (Nat.add (Nat.mul (nat_lit 4) ec95076_7715_1_357) ec95076_7715_1_403)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680564733841876927369471072632565661696) ec95076_7715_1_281 (ec95076_7715_1_899 q p P)) (Nat.add ec95076_7715_1_725 ec95076_7715_1_818) s → @LE.le Real Real.instLE (ec95076_7715_1_747 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec95076_7715_1_496 P)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_7715_1_1020 q p P (nat_lit 4611686018427387903)

theorem ec95076_7715_1_1022 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680564733841876927369471072632565661696) ec95076_7715_1_281 (ec95076_7715_1_899 q p P)) (Nat.add ec95076_7715_1_725 ec95076_7715_1_818) s → @LE.le Real Real.instLE (ec95076_7715_1_747 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec95076_7715_1_496 P)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_7715_1_1021 q p P (@Eq.refl Bool Bool.true)

theorem ec95076_7715_1_1023 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680564733841876927369471072632565661696) ec95076_7715_1_281 (ec95076_7715_1_899 q p P)) (Nat.add ec95076_7715_1_725 ec95076_7715_1_818) Bool.true → @LE.le Real Real.instLE (ec95076_7715_1_747 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec95076_7715_1_496 P)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_7715_1_1022 q p P Bool.true

theorem ec95076_7715_1_1031 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_7715_1_903 q p P) ec95076_7715_1_601 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_7715_1_903 q p P) (Nat.add ec95076_7715_1_354 ec95076_7715_1_601) (Bool.or Bool.true Bool.true) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_7715_1_905 q p P ec95076_7715_1_354 ec95076_7715_1_601 Bool.true Bool.true (ec95076_7715_1_1012 q p P)

theorem ec95076_7715_1_1065 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @LT.lt Real Real.instLT ec95076_7715_1_101 (ec95076_7715_1_747 q p P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_7715_1_903 q p P) (Nat.add ec95076_7715_1_328 ec95076_7715_1_403) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_7715_1_1003 q p P (ec95076_7715_1_954 q p P)

/-! ### The degree-zero controller -/

@[reducible] noncomputable def ec95076_10076_1_0 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (nat_lit 1)

@[reducible] noncomputable def ec95076_10076_1_33 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12259964326927113589125711584710181102159796136776302592) ec95076_10076_1_16

@[reducible] noncomputable def ec95076_10076_1_34 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 664613997892458157812832414654791680) ec95076_10076_1_17

@[reducible] noncomputable def ec95076_10076_1_37 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec95076_10076_1_0

@[reducible] noncomputable def ec95076_10076_1_72 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3460) ec95076_10076_1_42

@[reducible] noncomputable def ec95076_10076_1_73 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12259964326927113589125711584710181102159796136776302592) ec95076_10076_1_33

@[reducible] noncomputable def ec95076_10076_1_75 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 664613997892458157812832414654791680) ec95076_10076_1_34

@[reducible] noncomputable def ec95076_10076_1_76 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec95076_10076_1_37

@[reducible] noncomputable def ec95076_10076_1_84 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3702032) ec95076_10076_1_31

@[reducible] noncomputable def ec95076_10076_1_110 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3702032) ec95076_10076_1_84

@[reducible] noncomputable def ec95076_10076_1_116 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3460) ec95076_10076_1_72

@[reducible] noncomputable def ec95076_10076_1_117 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 664613997892458157812832414654791680) ec95076_10076_1_75

@[reducible] noncomputable def ec95076_10076_1_192 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3702032) ec95076_10076_1_110

@[reducible] noncomputable def ec95076_10076_1_248 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3702032) ec95076_10076_1_192

@[reducible] noncomputable def ec95076_10076_1_271 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3702032) ec95076_10076_1_248

@[reducible] noncomputable def ec95076_10076_1_274 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3702032) ec95076_10076_1_271

@[reducible] noncomputable def ec95076_10076_1_289 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3702032) ec95076_10076_1_274

@[reducible] noncomputable def ec95076_10076_1_303 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3702032) ec95076_10076_1_289

@[reducible] noncomputable def ec95076_10076_1_309 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3702032) ec95076_10076_1_303

@[reducible] noncomputable def ec95076_10076_1_321 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3702032) ec95076_10076_1_309

@[reducible] noncomputable def ec95076_10076_1_336 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3702032) ec95076_10076_1_321

@[reducible] noncomputable def ec95076_10076_1_575 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_10076_1_78 (ec95076_10076_1_554 P) (ec95076_10076_1_314 q p)

@[reducible] noncomputable def ec95076_10076_1_576 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec95076_10076_1_575 q p P)

@[reducible] noncomputable def ec95076_10076_1_578 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec95076_10076_1_0) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) ec95076_10076_1_0 (ec95076_10076_1_314 q p) (ec95076_10076_1_563 P)

@[reducible] noncomputable def ec95076_10076_1_581 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 8) (ec95076_10076_1_576 q p P)

@[reducible] noncomputable def ec95076_10076_1_584 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12259964326927113589125711584710181102159796136776302592) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12259964326927113589125711584710181102159796136776302592) ec95076_10076_1_33) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12259964326927113589125711584710181102159796136776302592) ec95076_10076_1_33 (ec95076_10076_1_314 q p) (ec95076_10076_1_566 P)

@[reducible] noncomputable def ec95076_10076_1_585 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 664613997892458157812832414654791680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 664613997892458157812832414654791680) ec95076_10076_1_34) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 664613997892458157812832414654791680) ec95076_10076_1_34 (ec95076_10076_1_314 q p) (ec95076_10076_1_565 P)

@[reducible] noncomputable def ec95076_10076_1_586 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1764) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1764) ec95076_10076_1_36) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_10076_1_66 (ec95076_10076_1_308 q p) (ec95076_10076_1_568 q p P)

@[reducible] noncomputable def ec95076_10076_1_589 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12259964326927113589125711584710181102159796136776302592) ec95076_10076_1_73 (ec95076_10076_1_584 q p P)

@[reducible] noncomputable def ec95076_10076_1_599 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_10076_1_144 (ec95076_10076_1_586 q p P)

@[reducible] noncomputable def ec95076_10076_1_609 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3460) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3460) ec95076_10076_1_72) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3460) ec95076_10076_1_72 (ec95076_10076_1_576 q p P) ec95076_10076_1_440

@[reducible] noncomputable def ec95076_10076_1_612 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3460) ec95076_10076_1_116 (ec95076_10076_1_609 q p P)

@[reducible] noncomputable def ec95076_10076_1_624 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3702032) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3702032) ec95076_10076_1_84) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3702032) ec95076_10076_1_84 (ec95076_10076_1_576 q p P) ec95076_10076_1_521

@[reducible] noncomputable def ec95076_10076_1_631 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1764) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1764) ec95076_10076_1_36) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_10076_1_66 (ec95076_10076_1_576 q p P) (ec95076_10076_1_569 q p P)

@[reducible] noncomputable def ec95076_10076_1_636 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_10076_1_144 (ec95076_10076_1_631 q p P)

@[reducible] noncomputable def ec95076_10076_1_639 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec95076_10076_1_37) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) ec95076_10076_1_37 (ec95076_10076_1_575 q p P) (ec95076_10076_1_578 q p P)

@[reducible] noncomputable def ec95076_10076_1_645 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec95076_10076_1_76 (ec95076_10076_1_639 q p P)

@[reducible] noncomputable def ec95076_10076_1_648 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 664613997892458157812832414654791680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 664613997892458157812832414654791680) ec95076_10076_1_75) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 664613997892458157812832414654791680) ec95076_10076_1_75 (ec95076_10076_1_575 q p P) (ec95076_10076_1_585 q p P)

@[reducible] noncomputable def ec95076_10076_1_652 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 664613997892458157812832414654791680) ec95076_10076_1_117 (ec95076_10076_1_648 q p P)

@[reducible] noncomputable def ec95076_10076_1_659 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3702032) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3702032) ec95076_10076_1_110) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3702032) ec95076_10076_1_110 (ec95076_10076_1_559 P) (ec95076_10076_1_624 q p P)

@[reducible] noncomputable def ec95076_10076_1_660 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3702032) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3702032) ec95076_10076_1_192) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3702032) ec95076_10076_1_192 ec95076_10076_1_28 (ec95076_10076_1_659 q p P)

@[reducible] noncomputable def ec95076_10076_1_662 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3702032) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3702032) ec95076_10076_1_248) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3702032) ec95076_10076_1_248 (ec95076_10076_1_50 q p) (ec95076_10076_1_660 q p P)

@[reducible] noncomputable def ec95076_10076_1_663 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3702032) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3702032) ec95076_10076_1_271) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3702032) ec95076_10076_1_271 ec95076_10076_1_27 (ec95076_10076_1_662 q p P)

@[reducible] noncomputable def ec95076_10076_1_664 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3702032) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3702032) ec95076_10076_1_274) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3702032) ec95076_10076_1_274 ec95076_10076_1_26 (ec95076_10076_1_663 q p P)

@[reducible] noncomputable def ec95076_10076_1_670 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3702032) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3702032) ec95076_10076_1_289) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3702032) ec95076_10076_1_289 (ec95076_10076_1_560 q p P) (ec95076_10076_1_664 q p P)

@[reducible] noncomputable def ec95076_10076_1_672 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3702032) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3702032) ec95076_10076_1_303) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3702032) ec95076_10076_1_303 ec95076_10076_1_29 (ec95076_10076_1_670 q p P)

@[reducible] noncomputable def ec95076_10076_1_674 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3702032) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3702032) ec95076_10076_1_309) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3702032) ec95076_10076_1_309 (ec95076_10076_1_306 q p) (ec95076_10076_1_672 q p P)

@[reducible] noncomputable def ec95076_10076_1_676 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3702032) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3702032) ec95076_10076_1_321) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3702032) ec95076_10076_1_321 (ec95076_10076_1_550 P) (ec95076_10076_1_674 q p P)

@[reducible] noncomputable def ec95076_10076_1_681 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3702032) ec95076_10076_1_336 (ec95076_10076_1_676 q p P)

@[reducible] noncomputable def ec95076_10076_1_846 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_10076_1_314 q p

@[reducible] noncomputable def ec95076_10076_1_847 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_10076_1_308 q p

@[reducible] noncomputable def ec95076_10076_1_849 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_10076_1_297 q p

@[reducible] noncomputable def ec95076_10076_1_851 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_10076_1_575 q p P

@[reducible] noncomputable def ec95076_10076_1_857 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_10076_1_652 q p P

@[reducible] noncomputable def ec95076_10076_1_859 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec95076_10076_1_0) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_10076_1_578 q p P

@[reducible] noncomputable def ec95076_10076_1_860 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1764) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1764) ec95076_10076_1_11) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_10076_1_569 q p P

@[reducible] noncomputable def ec95076_10076_1_869 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_10076_1_612 q p P

@[reducible] noncomputable def ec95076_10076_1_880 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_10076_1_573 q p P

@[reducible] noncomputable def ec95076_10076_1_881 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_10076_1_636 q p P

@[reducible] noncomputable def ec95076_10076_1_885 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_10076_1_576 q p P

@[reducible] noncomputable def ec95076_10076_1_887 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_10076_1_645 q p P

@[reducible] noncomputable def ec95076_10076_1_888 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_10076_1_581 q p P

@[reducible] noncomputable def ec95076_10076_1_894 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_10076_1_562 q p P

@[reducible] noncomputable def ec95076_10076_1_899 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_10076_1_556 q p P

@[reducible] noncomputable def ec95076_10076_1_902 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_10076_1_560 q p P

@[reducible] noncomputable def ec95076_10076_1_904 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 664613997892458157812832414654791680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 664613997892458157812832414654791680) ec95076_10076_1_34) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_10076_1_585 q p P

@[reducible] noncomputable def ec95076_10076_1_905 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_10076_1_589 q p P

@[reducible] noncomputable def ec95076_10212_1_1 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)

@[reducible] noncomputable def ec95076_10212_1_4 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p

@[reducible] noncomputable def ec95076_10212_1_5 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 59051088) (nat_lit 1)

@[reducible] noncomputable def ec95076_10212_1_6 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4) (nat_lit 1)

@[reducible] noncomputable def ec95076_10212_1_7 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) (nat_lit 1)

@[reducible] noncomputable def ec95076_10212_1_15 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 59051088) ec95076_10212_1_5

@[reducible] noncomputable def ec95076_10212_1_18 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec95076_10212_1_4 q p)

@[reducible] noncomputable def ec95076_10212_1_19 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec95076_10212_1_1

@[reducible] noncomputable def ec95076_10212_1_22 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) ec95076_10212_1_7

@[reducible] noncomputable def ec95076_10212_1_29 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec95076_10212_1_19

@[reducible] noncomputable def ec95076_10212_1_31 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 59051088) ec95076_10212_1_15

@[reducible] noncomputable def ec95076_10212_1_41 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 59051088) ec95076_10212_1_31

@[reducible] noncomputable def ec95076_10212_1_45 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40004) (nat_lit 1) ec95076_10212_1_28 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40004))

@[reducible] noncomputable def ec95076_10212_1_47 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 59051088) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 59051088) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 59051088) (nat_lit 1) ec95076_10212_1_28 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 59051088))

@[reducible] noncomputable def ec95076_10212_1_48 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 59051088) ec95076_10212_1_41

@[reducible] noncomputable def ec95076_10212_1_52 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 59051088) ec95076_10212_1_48

@[reducible] noncomputable def ec95076_10212_1_58 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Nat → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_10212_1_50 (ec95076_10212_1_4 q p)

@[reducible] noncomputable def ec95076_10212_1_59 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 59051088) ec95076_10212_1_52

@[reducible] noncomputable def ec95076_10212_1_60 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 59051088) ec95076_10212_1_59

@[reducible] noncomputable def ec95076_10212_1_61 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 59051088) ec95076_10212_1_60

@[reducible] noncomputable def ec95076_10212_1_64 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_10212_1_58 q p ec95076_10212_1_21

@[reducible] noncomputable def ec95076_10212_1_65 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_10212_1_58 q p ec95076_10212_1_20

@[reducible] noncomputable def ec95076_10212_1_66 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_10212_1_58 q p ec95076_10212_1_16

@[reducible] noncomputable def ec95076_10212_1_68 :
    OAI.NumberTheory.Transcendence.Tensor.Plane → Fin ec95076_10212_1_13 → Real :=
  fun (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @WithLp.ofLp (@OfNat.ofNat ENNReal (nat_lit 2) (@instOfNatAtLeastTwo ENNReal (nat_lit 2) (@AddMonoidWithOne.toNatCast ENNReal (@AddCommMonoidWithOne.toAddMonoidWithOne ENNReal ENNReal.instAddCommMonoidWithOne)) PiLp.innerProductSpace._proof_1)) (Fin ec95076_10212_1_13 → Real) P

@[reducible] noncomputable def ec95076_10212_1_70 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 59051088) ec95076_10212_1_61

@[reducible] noncomputable def ec95076_10212_1_71 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec95076_10212_1_66 q p)

@[reducible] noncomputable def ec95076_10212_1_72 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec95076_10212_1_65 q p)

@[reducible] noncomputable def ec95076_10212_1_74 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec95076_10212_1_64 q p)

@[reducible] noncomputable def ec95076_10212_1_75 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 59051088) ec95076_10212_1_70

@[reducible] noncomputable def ec95076_10212_1_76 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @Inv.inv Real Real.instInv (ec95076_10212_1_64 q p)

@[reducible] noncomputable def ec95076_10212_1_77 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 59051088) ec95076_10212_1_75

@[reducible] noncomputable def ec95076_10212_1_78 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec95076_10212_1_76 q p)

@[reducible] noncomputable def ec95076_10212_1_79 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 59051088) ec95076_10212_1_77

@[reducible] noncomputable def ec95076_10212_1_80 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 59051088) ec95076_10212_1_79

@[reducible] noncomputable def ec95076_10212_1_82 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 59051088) ec95076_10212_1_80

@[reducible] noncomputable def ec95076_10212_1_95 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 59051088) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 59051088) ec95076_10212_1_5) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 59051088) ec95076_10212_1_5 ec95076_10212_1_67 ec95076_10212_1_47

@[reducible] noncomputable def ec95076_10212_1_106 :
    OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @Neg.neg Real Real.instNeg (ec95076_10212_1_68 P (@ec95076_10212_1_30 (nat_lit 1) (@ec95076_10212_1_49 (nat_lit 1))))

@[reducible] noncomputable def ec95076_10212_1_108 :
    OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @abs Real Real.lattice Real.instAddGroup (ec95076_10212_1_68 P (@ec95076_10212_1_30 (nat_lit 0) (@ec95076_10212_1_49 (nat_lit 0))))

@[reducible] noncomputable def ec95076_10212_1_114 :
    OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec95076_10212_1_108 P)

@[reducible] noncomputable def ec95076_10212_1_119 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) ec95076_10212_1_7) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40004) ec95076_10212_1_7 ec95076_10212_1_91 ec95076_10212_1_45

@[reducible] noncomputable def ec95076_10212_1_123 :
    OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @Max.max Real Real.instMax (ec95076_10212_1_106 P) ec95076_10212_1_25

@[reducible] noncomputable def ec95076_10212_1_124 :
    OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec95076_10212_1_123 P)

@[reducible] noncomputable def ec95076_10212_1_135 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40004) ec95076_10212_1_22 ec95076_10212_1_119

@[reducible] noncomputable def ec95076_10212_1_137 :
    OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4) (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4) (nat_lit 1) (ec95076_10212_1_123 P) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4))

@[reducible] noncomputable def ec95076_10212_1_138 :
    OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (nat_lit 1) (ec95076_10212_1_123 P) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

@[reducible] noncomputable def ec95076_10212_1_143 :
    OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4) ec95076_10212_1_6 (ec95076_10212_1_137 P)

@[reducible] noncomputable def ec95076_10212_1_151 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 59051088) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 59051088) ec95076_10212_1_15) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 59051088) ec95076_10212_1_15 ec95076_10212_1_96 ec95076_10212_1_95

@[reducible] noncomputable def ec95076_10212_1_158 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 59051088) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 59051088) ec95076_10212_1_31) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 59051088) ec95076_10212_1_31 ec95076_10212_1_11 ec95076_10212_1_151

@[reducible] noncomputable def ec95076_10212_1_164 :
    OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (ec95076_10212_1_108 P) (ec95076_10212_1_123 P)

@[reducible] noncomputable def ec95076_10212_1_165 :
    OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec95076_10212_1_164 P)

@[reducible] noncomputable def ec95076_10212_1_166 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 59051088) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 59051088) ec95076_10212_1_41) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 59051088) ec95076_10212_1_41 ec95076_10212_1_12 ec95076_10212_1_158

@[reducible] noncomputable def ec95076_10212_1_168 :
    OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec95076_10212_1_1) :=
  fun (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) ec95076_10212_1_1 (ec95076_10212_1_108 P) (ec95076_10212_1_138 P)

@[reducible] noncomputable def ec95076_10212_1_180 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 59051088) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 59051088) ec95076_10212_1_48) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 59051088) ec95076_10212_1_48 ec95076_10212_1_10 ec95076_10212_1_166

@[reducible] noncomputable def ec95076_10212_1_184 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec95076_10212_1_66 q p) (ec95076_10212_1_164 P)

@[reducible] noncomputable def ec95076_10212_1_185 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec95076_10212_1_184 q p P)

@[reducible] noncomputable def ec95076_10212_1_186 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 59051088) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 59051088) ec95076_10212_1_52) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 59051088) ec95076_10212_1_52 ec95076_10212_1_9 ec95076_10212_1_180

@[reducible] noncomputable def ec95076_10212_1_194 :
    OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec95076_10212_1_19) :=
  fun (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) ec95076_10212_1_19 (ec95076_10212_1_164 P) (ec95076_10212_1_168 P)

@[reducible] noncomputable def ec95076_10212_1_198 :
    OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec95076_10212_1_29 (ec95076_10212_1_194 P)

@[reducible] noncomputable def ec95076_10212_1_207 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 59051088) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 59051088) ec95076_10212_1_59) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 59051088) ec95076_10212_1_59 (ec95076_10212_1_185 q p P) ec95076_10212_1_186

@[reducible] noncomputable def ec95076_10212_1_209 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 59051088) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 59051088) ec95076_10212_1_60) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 59051088) ec95076_10212_1_60 (ec95076_10212_1_71 q p) (ec95076_10212_1_207 q p P)

@[reducible] noncomputable def ec95076_10212_1_212 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 59051088) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 59051088) ec95076_10212_1_61) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 59051088) ec95076_10212_1_61 (ec95076_10212_1_165 P) (ec95076_10212_1_209 q p P)

@[reducible] noncomputable def ec95076_10212_1_214 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 59051088) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 59051088) ec95076_10212_1_70) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 59051088) ec95076_10212_1_70 (ec95076_10212_1_72 q p) (ec95076_10212_1_212 q p P)

@[reducible] noncomputable def ec95076_10212_1_215 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 59051088) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 59051088) ec95076_10212_1_75) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 59051088) ec95076_10212_1_75 (ec95076_10212_1_18 q p) (ec95076_10212_1_214 q p P)

@[reducible] noncomputable def ec95076_10212_1_216 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 59051088) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 59051088) ec95076_10212_1_77) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 59051088) ec95076_10212_1_77 (ec95076_10212_1_78 q p) (ec95076_10212_1_215 q p P)

@[reducible] noncomputable def ec95076_10212_1_217 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 59051088) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 59051088) ec95076_10212_1_79) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 59051088) ec95076_10212_1_79 (ec95076_10212_1_74 q p) (ec95076_10212_1_216 q p P)

@[reducible] noncomputable def ec95076_10212_1_220 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 59051088) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 59051088) ec95076_10212_1_80) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 59051088) ec95076_10212_1_80 (ec95076_10212_1_114 P) (ec95076_10212_1_217 q p P)

@[reducible] noncomputable def ec95076_10212_1_223 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 59051088) ec95076_10212_1_82 (ec95076_10212_1_220 q p P)

@[reducible] noncomputable def ec95076_10212_1_354 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_10212_1_78 q p

@[reducible] noncomputable def ec95076_10212_1_356 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_10212_1_76 q p

@[reducible] noncomputable def ec95076_10372_1_0 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) (nat_lit 1)

@[reducible] noncomputable def ec95076_10372_1_2 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)

@[reducible] noncomputable def ec95076_10372_1_3 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p

@[reducible] noncomputable def ec95076_10372_1_4 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14798640) (nat_lit 1)

@[reducible] noncomputable def ec95076_10372_1_14 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14798640) ec95076_10372_1_4

@[reducible] noncomputable def ec95076_10372_1_17 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec95076_10372_1_2

@[reducible] noncomputable def ec95076_10372_1_19 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec95076_10372_1_3 q p)

@[reducible] noncomputable def ec95076_10372_1_20 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) ec95076_10372_1_0

@[reducible] noncomputable def ec95076_10372_1_28 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14798640) ec95076_10372_1_14

@[reducible] noncomputable def ec95076_10372_1_39 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14798640) ec95076_10372_1_28

@[reducible] noncomputable def ec95076_10372_1_42 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14798640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14798640) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14798640) (nat_lit 1) ec95076_10372_1_22 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 14798640))

@[reducible] noncomputable def ec95076_10372_1_43 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14798640) ec95076_10372_1_39

@[reducible] noncomputable def ec95076_10372_1_44 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40004) (nat_lit 1) ec95076_10372_1_22 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40004))

@[reducible] noncomputable def ec95076_10372_1_48 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14798640) ec95076_10372_1_43

@[reducible] noncomputable def ec95076_10372_1_50 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Nat → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_10372_1_45 (ec95076_10372_1_3 q p)

@[reducible] noncomputable def ec95076_10372_1_51 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14798640) ec95076_10372_1_48

@[reducible] noncomputable def ec95076_10372_1_52 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14798640) ec95076_10372_1_51

@[reducible] noncomputable def ec95076_10372_1_54 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14798640) ec95076_10372_1_52

@[reducible] noncomputable def ec95076_10372_1_58 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_10372_1_50 q p ec95076_10372_1_15

@[reducible] noncomputable def ec95076_10372_1_59 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_10372_1_50 q p ec95076_10372_1_18

@[reducible] noncomputable def ec95076_10372_1_60 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14798640) ec95076_10372_1_54

@[reducible] noncomputable def ec95076_10372_1_61 :
    OAI.NumberTheory.Transcendence.Tensor.Plane → Fin ec95076_10372_1_12 → Real :=
  fun (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @WithLp.ofLp (@OfNat.ofNat ENNReal (nat_lit 2) (@instOfNatAtLeastTwo ENNReal (nat_lit 2) (@AddMonoidWithOne.toNatCast ENNReal (@AddCommMonoidWithOne.toAddMonoidWithOne ENNReal ENNReal.instAddCommMonoidWithOne)) PiLp.innerProductSpace._proof_1)) (Fin ec95076_10372_1_12 → Real) P

@[reducible] noncomputable def ec95076_10372_1_63 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec95076_10372_1_59 q p)

@[reducible] noncomputable def ec95076_10372_1_64 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec95076_10372_1_58 q p)

@[reducible] noncomputable def ec95076_10372_1_65 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14798640) ec95076_10372_1_60

@[reducible] noncomputable def ec95076_10372_1_66 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14798640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14798640) ec95076_10372_1_4) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14798640) ec95076_10372_1_4 ec95076_10372_1_34 ec95076_10372_1_42

@[reducible] noncomputable def ec95076_10372_1_67 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14798640) ec95076_10372_1_65

@[reducible] noncomputable def ec95076_10372_1_68 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14798640) ec95076_10372_1_67

@[reducible] noncomputable def ec95076_10372_1_69 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14798640) ec95076_10372_1_68

@[reducible] noncomputable def ec95076_10372_1_105 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) ec95076_10372_1_0) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40004) ec95076_10372_1_0 ec95076_10372_1_82 ec95076_10372_1_44

@[reducible] noncomputable def ec95076_10372_1_112 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40004) ec95076_10372_1_20 ec95076_10372_1_105

@[reducible] noncomputable def ec95076_10372_1_118 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14798640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14798640) ec95076_10372_1_14) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14798640) ec95076_10372_1_14 ec95076_10372_1_85 ec95076_10372_1_66

@[reducible] noncomputable def ec95076_10372_1_136 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14798640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14798640) ec95076_10372_1_28) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14798640) ec95076_10372_1_28 ec95076_10372_1_62 ec95076_10372_1_118

@[reducible] noncomputable def ec95076_10372_1_139 :
    OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (@abs Real Real.lattice Real.instAddGroup (ec95076_10372_1_61 P (@ec95076_10372_1_29 (nat_lit 0) (@ec95076_10372_1_46 (nat_lit 0))))) (@Max.max Real Real.instMax (@Neg.neg Real Real.instNeg (ec95076_10372_1_61 P (@ec95076_10372_1_29 (nat_lit 1) (@ec95076_10372_1_46 (nat_lit 1))))) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))

@[reducible] noncomputable def ec95076_10372_1_141 :
    OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec95076_10372_1_139 P)

@[reducible] noncomputable def ec95076_10372_1_148 :
    OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_10372_1_32 ec95076_10372_1_53 (ec95076_10372_1_139 P)

@[reducible] noncomputable def ec95076_10372_1_150 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_10372_1_32 (ec95076_10372_1_58 q p) (ec95076_10372_1_139 P)

@[reducible] noncomputable def ec95076_10372_1_151 :
    OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec95076_10372_1_148 P)

@[reducible] noncomputable def ec95076_10372_1_153 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec95076_10372_1_150 q p P)

@[reducible] noncomputable def ec95076_10372_1_155 :
    OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (nat_lit 1) (ec95076_10372_1_148 P) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

@[reducible] noncomputable def ec95076_10372_1_166 :
    OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14798640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14798640) ec95076_10372_1_39) :=
  fun (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14798640) ec95076_10372_1_39 (ec95076_10372_1_151 P) ec95076_10372_1_136

@[reducible] noncomputable def ec95076_10372_1_167 :
    OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec95076_10372_1_2) :=
  fun (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) ec95076_10372_1_2 (ec95076_10372_1_139 P) (ec95076_10372_1_155 P)

@[reducible] noncomputable def ec95076_10372_1_169 :
    OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec95076_10372_1_17 (ec95076_10372_1_167 P)

@[reducible] noncomputable def ec95076_10372_1_172 :
    OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14798640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14798640) ec95076_10372_1_43) :=
  fun (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14798640) ec95076_10372_1_43 ec95076_10372_1_9 (ec95076_10372_1_166 P)

@[reducible] noncomputable def ec95076_10372_1_173 :
    OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14798640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14798640) ec95076_10372_1_48) :=
  fun (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14798640) ec95076_10372_1_48 ec95076_10372_1_10 (ec95076_10372_1_172 P)

@[reducible] noncomputable def ec95076_10372_1_175 :
    OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14798640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14798640) ec95076_10372_1_51) :=
  fun (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14798640) ec95076_10372_1_51 ec95076_10372_1_11 (ec95076_10372_1_173 P)

@[reducible] noncomputable def ec95076_10372_1_176 :
    OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14798640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14798640) ec95076_10372_1_52) :=
  fun (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14798640) ec95076_10372_1_52 ec95076_10372_1_8 (ec95076_10372_1_175 P)

@[reducible] noncomputable def ec95076_10372_1_180 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14798640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14798640) ec95076_10372_1_54) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14798640) ec95076_10372_1_54 (ec95076_10372_1_153 q p P) (ec95076_10372_1_176 P)

@[reducible] noncomputable def ec95076_10372_1_181 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14798640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14798640) ec95076_10372_1_60) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14798640) ec95076_10372_1_60 (ec95076_10372_1_64 q p) (ec95076_10372_1_180 q p P)

@[reducible] noncomputable def ec95076_10372_1_183 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14798640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14798640) ec95076_10372_1_65) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14798640) ec95076_10372_1_65 (ec95076_10372_1_141 P) (ec95076_10372_1_181 q p P)

@[reducible] noncomputable def ec95076_10372_1_184 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14798640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14798640) ec95076_10372_1_67) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14798640) ec95076_10372_1_67 (ec95076_10372_1_63 q p) (ec95076_10372_1_183 q p P)

@[reducible] noncomputable def ec95076_10372_1_185 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14798640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14798640) ec95076_10372_1_68) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14798640) ec95076_10372_1_68 (ec95076_10372_1_19 q p) (ec95076_10372_1_184 q p P)

@[reducible] noncomputable def ec95076_10372_1_187 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 14798640) ec95076_10372_1_69 (ec95076_10372_1_185 q p P)

@[reducible] noncomputable def ec95076_11837_1_1 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)

@[reducible] noncomputable def ec95076_11837_1_2 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p

@[reducible] noncomputable def ec95076_11837_1_3 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 481448) (nat_lit 1)

@[reducible] noncomputable def ec95076_11837_1_5 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) (nat_lit 1)

@[reducible] noncomputable def ec95076_11837_1_15 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 481448) ec95076_11837_1_3

@[reducible] noncomputable def ec95076_11837_1_16 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec95076_11837_1_2 q p)

@[reducible] noncomputable def ec95076_11837_1_19 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec95076_11837_1_1

@[reducible] noncomputable def ec95076_11837_1_21 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) ec95076_11837_1_5

@[reducible] noncomputable def ec95076_11837_1_31 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 481448) ec95076_11837_1_15

@[reducible] noncomputable def ec95076_11837_1_40 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 481448) ec95076_11837_1_31

@[reducible] noncomputable def ec95076_11837_1_42 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40004) (nat_lit 1) ec95076_11837_1_25 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40004))

@[reducible] noncomputable def ec95076_11837_1_43 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 481448) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 481448) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 481448) (nat_lit 1) ec95076_11837_1_25 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 481448))

@[reducible] noncomputable def ec95076_11837_1_45 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 481448) ec95076_11837_1_40

@[reducible] noncomputable def ec95076_11837_1_48 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 481448) ec95076_11837_1_45

@[reducible] noncomputable def ec95076_11837_1_51 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 481448) ec95076_11837_1_48

@[reducible] noncomputable def ec95076_11837_1_52 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Nat → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_11837_1_47 (ec95076_11837_1_2 q p)

@[reducible] noncomputable def ec95076_11837_1_53 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 481448) ec95076_11837_1_51

@[reducible] noncomputable def ec95076_11837_1_57 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 481448) ec95076_11837_1_53

@[reducible] noncomputable def ec95076_11837_1_60 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 481448) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 481448) ec95076_11837_1_3) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 481448) ec95076_11837_1_3 ec95076_11837_1_14 ec95076_11837_1_43

@[reducible] noncomputable def ec95076_11837_1_61 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_11837_1_52 q p ec95076_11837_1_20

@[reducible] noncomputable def ec95076_11837_1_62 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_11837_1_52 q p ec95076_11837_1_23

@[reducible] noncomputable def ec95076_11837_1_63 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 481448) ec95076_11837_1_57

@[reducible] noncomputable def ec95076_11837_1_65 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec95076_11837_1_62 q p)

@[reducible] noncomputable def ec95076_11837_1_68 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec95076_11837_1_61 q p)

@[reducible] noncomputable def ec95076_11837_1_70 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_11837_1_8 (ec95076_11837_1_61 q p)

@[reducible] noncomputable def ec95076_11837_1_71 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_11837_1_8 (ec95076_11837_1_62 q p)

@[reducible] noncomputable def ec95076_11837_1_72 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 481448) ec95076_11837_1_63

@[reducible] noncomputable def ec95076_11837_1_73 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec95076_11837_1_70 q p)

@[reducible] noncomputable def ec95076_11837_1_74 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 481448) ec95076_11837_1_72

@[reducible] noncomputable def ec95076_11837_1_75 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec95076_11837_1_71 q p)

@[reducible] noncomputable def ec95076_11837_1_76 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 481448) ec95076_11837_1_74

@[reducible] noncomputable def ec95076_11837_1_77 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 481448) ec95076_11837_1_76

@[reducible] noncomputable def ec95076_11837_1_79 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 481448) ec95076_11837_1_77

@[reducible] noncomputable def ec95076_11837_1_80 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 481448) ec95076_11837_1_79

@[reducible] noncomputable def ec95076_11837_1_105 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 481448) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 481448) ec95076_11837_1_15) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 481448) ec95076_11837_1_15 ec95076_11837_1_64 ec95076_11837_1_60

@[reducible] noncomputable def ec95076_11837_1_106 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_11837_1_32 ec95076_11837_1_54 (ec95076_11837_1_70 q p)

@[reducible] noncomputable def ec95076_11837_1_110 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec95076_11837_1_106 q p)

@[reducible] noncomputable def ec95076_11837_1_114 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (ec95076_11837_1_71 q p) ec95076_11837_1_59

@[reducible] noncomputable def ec95076_11837_1_115 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) ec95076_11837_1_5) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40004) ec95076_11837_1_5 ec95076_11837_1_85 ec95076_11837_1_42

@[reducible] noncomputable def ec95076_11837_1_116 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_11837_1_32 (ec95076_11837_1_71 q p) ec95076_11837_1_69

@[reducible] noncomputable def ec95076_11837_1_119 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec95076_11837_1_116 q p)

@[reducible] noncomputable def ec95076_11837_1_123 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (nat_lit 1) (ec95076_11837_1_116 q p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

@[reducible] noncomputable def ec95076_11837_1_129 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40004) ec95076_11837_1_21 ec95076_11837_1_115

@[reducible] noncomputable def ec95076_11837_1_143 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 481448) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 481448) ec95076_11837_1_31) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 481448) ec95076_11837_1_31 (ec95076_11837_1_75 q p) ec95076_11837_1_105

@[reducible] noncomputable def ec95076_11837_1_145 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec95076_11837_1_1) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) ec95076_11837_1_1 (ec95076_11837_1_71 q p) (ec95076_11837_1_123 q p)

@[reducible] noncomputable def ec95076_11837_1_148 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec95076_11837_1_19 (ec95076_11837_1_145 q p)

@[reducible] noncomputable def ec95076_11837_1_171 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 481448) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 481448) ec95076_11837_1_40) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 481448) ec95076_11837_1_40 (ec95076_11837_1_65 q p) (ec95076_11837_1_143 q p)

@[reducible] noncomputable def ec95076_11837_1_176 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 481448) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 481448) ec95076_11837_1_45) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 481448) ec95076_11837_1_45 (ec95076_11837_1_73 q p) (ec95076_11837_1_171 q p)

@[reducible] noncomputable def ec95076_11837_1_185 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 481448) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 481448) ec95076_11837_1_48) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 481448) ec95076_11837_1_48 (ec95076_11837_1_68 q p) (ec95076_11837_1_176 q p)

@[reducible] noncomputable def ec95076_11837_1_188 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 481448) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 481448) ec95076_11837_1_51) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 481448) ec95076_11837_1_51 (ec95076_11837_1_16 q p) (ec95076_11837_1_185 q p)

@[reducible] noncomputable def ec95076_11837_1_192 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 481448) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 481448) ec95076_11837_1_53) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 481448) ec95076_11837_1_53 ec95076_11837_1_89 (ec95076_11837_1_188 q p)

@[reducible] noncomputable def ec95076_11837_1_196 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 481448) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 481448) ec95076_11837_1_57) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 481448) ec95076_11837_1_57 (ec95076_11837_1_119 q p) (ec95076_11837_1_192 q p)

@[reducible] noncomputable def ec95076_11837_1_198 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 481448) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 481448) ec95076_11837_1_63) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 481448) ec95076_11837_1_63 (ec95076_11837_1_110 q p) (ec95076_11837_1_196 q p)

@[reducible] noncomputable def ec95076_11837_1_200 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 481448) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 481448) ec95076_11837_1_72) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 481448) ec95076_11837_1_72 ec95076_11837_1_12 (ec95076_11837_1_198 q p)

@[reducible] noncomputable def ec95076_11837_1_201 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 481448) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 481448) ec95076_11837_1_74) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 481448) ec95076_11837_1_74 ec95076_11837_1_9 (ec95076_11837_1_200 q p)

@[reducible] noncomputable def ec95076_11837_1_202 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 481448) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 481448) ec95076_11837_1_76) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 481448) ec95076_11837_1_76 ec95076_11837_1_11 (ec95076_11837_1_201 q p)

@[reducible] noncomputable def ec95076_11837_1_204 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 481448) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 481448) ec95076_11837_1_77) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 481448) ec95076_11837_1_77 ec95076_11837_1_13 (ec95076_11837_1_202 q p)

@[reducible] noncomputable def ec95076_11837_1_205 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 481448) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 481448) ec95076_11837_1_79) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 481448) ec95076_11837_1_79 ec95076_11837_1_10 (ec95076_11837_1_204 q p)

@[reducible] noncomputable def ec95076_11837_1_206 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 481448) ec95076_11837_1_80 (ec95076_11837_1_205 q p)

@[reducible] noncomputable def ec95076_11837_1_353 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_11837_1_116 q p

@[reducible] noncomputable def ec95076_11837_1_355 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_11837_1_123 q p

@[reducible] noncomputable def ec95076_11837_1_356 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_11837_1_71 q p

@[reducible] noncomputable def ec95076_11837_1_357 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_11837_1_106 q p

@[reducible] noncomputable def ec95076_11837_1_359 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_11837_1_148 q p

@[reducible] noncomputable def ec95076_11931_1_1 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p

@[reducible] noncomputable def ec95076_11931_1_2 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)

@[reducible] noncomputable def ec95076_11931_1_4 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 30000) (nat_lit 1)

@[reducible] noncomputable def ec95076_11931_1_5 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) (nat_lit 1)

@[reducible] noncomputable def ec95076_11931_1_14 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec95076_11931_1_2

@[reducible] noncomputable def ec95076_11931_1_17 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 30000) ec95076_11931_1_4

@[reducible] noncomputable def ec95076_11931_1_18 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec95076_11931_1_1 q p)

@[reducible] noncomputable def ec95076_11931_1_19 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) ec95076_11931_1_5

@[reducible] noncomputable def ec95076_11931_1_29 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 30000) ec95076_11931_1_17

@[reducible] noncomputable def ec95076_11931_1_35 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 30000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 30000) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 30000) (nat_lit 1) ec95076_11931_1_10 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 30000))

@[reducible] noncomputable def ec95076_11931_1_39 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 30000) ec95076_11931_1_29

@[reducible] noncomputable def ec95076_11931_1_41 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40004) (nat_lit 1) ec95076_11931_1_27 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40004))

@[reducible] noncomputable def ec95076_11931_1_42 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 30000) ec95076_11931_1_39

@[reducible] noncomputable def ec95076_11931_1_46 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 30000) ec95076_11931_1_42

@[reducible] noncomputable def ec95076_11931_1_49 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 30000) ec95076_11931_1_46

@[reducible] noncomputable def ec95076_11931_1_50 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Nat → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_11931_1_44 (ec95076_11931_1_1 q p)

@[reducible] noncomputable def ec95076_11931_1_51 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 30000) ec95076_11931_1_49

@[reducible] noncomputable def ec95076_11931_1_54 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 30000) ec95076_11931_1_51

@[reducible] noncomputable def ec95076_11931_1_57 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_11931_1_50 q p ec95076_11931_1_16

@[reducible] noncomputable def ec95076_11931_1_58 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_11931_1_50 q p ec95076_11931_1_21

@[reducible] noncomputable def ec95076_11931_1_59 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 30000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 30000) ec95076_11931_1_4) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 30000) ec95076_11931_1_4 ec95076_11931_1_27 ec95076_11931_1_35

@[reducible] noncomputable def ec95076_11931_1_60 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 30000) ec95076_11931_1_54

@[reducible] noncomputable def ec95076_11931_1_63 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec95076_11931_1_57 q p)

@[reducible] noncomputable def ec95076_11931_1_66 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec95076_11931_1_58 q p)

@[reducible] noncomputable def ec95076_11931_1_67 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_11931_1_7 (ec95076_11931_1_57 q p)

@[reducible] noncomputable def ec95076_11931_1_68 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 30000) ec95076_11931_1_60

@[reducible] noncomputable def ec95076_11931_1_69 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_11931_1_7 (ec95076_11931_1_58 q p)

@[reducible] noncomputable def ec95076_11931_1_70 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec95076_11931_1_69 q p)

@[reducible] noncomputable def ec95076_11931_1_71 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec95076_11931_1_67 q p)

@[reducible] noncomputable def ec95076_11931_1_72 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 30000) ec95076_11931_1_68

@[reducible] noncomputable def ec95076_11931_1_73 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 30000) ec95076_11931_1_72

@[reducible] noncomputable def ec95076_11931_1_75 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 30000) ec95076_11931_1_73

@[reducible] noncomputable def ec95076_11931_1_76 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 30000) ec95076_11931_1_75

@[reducible] noncomputable def ec95076_11931_1_102 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 30000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 30000) ec95076_11931_1_17) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 30000) ec95076_11931_1_17 ec95076_11931_1_61 ec95076_11931_1_59

@[reducible] noncomputable def ec95076_11931_1_107 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_11931_1_28 ec95076_11931_1_52 (ec95076_11931_1_67 q p)

@[reducible] noncomputable def ec95076_11931_1_109 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (ec95076_11931_1_69 q p) ec95076_11931_1_52

@[reducible] noncomputable def ec95076_11931_1_110 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec95076_11931_1_107 q p)

@[reducible] noncomputable def ec95076_11931_1_112 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_11931_1_28 (ec95076_11931_1_69 q p) ec95076_11931_1_62

@[reducible] noncomputable def ec95076_11931_1_113 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) ec95076_11931_1_5) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40004) ec95076_11931_1_5 ec95076_11931_1_85 ec95076_11931_1_41

@[reducible] noncomputable def ec95076_11931_1_116 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec95076_11931_1_112 q p)

@[reducible] noncomputable def ec95076_11931_1_119 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (nat_lit 1) (ec95076_11931_1_112 q p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

@[reducible] noncomputable def ec95076_11931_1_125 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40004) ec95076_11931_1_19 ec95076_11931_1_113

@[reducible] noncomputable def ec95076_11931_1_137 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 30000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 30000) ec95076_11931_1_29) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 30000) ec95076_11931_1_29 (ec95076_11931_1_70 q p) ec95076_11931_1_102

@[reducible] noncomputable def ec95076_11931_1_139 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec95076_11931_1_2) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) ec95076_11931_1_2 (ec95076_11931_1_69 q p) (ec95076_11931_1_119 q p)

@[reducible] noncomputable def ec95076_11931_1_145 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec95076_11931_1_14 (ec95076_11931_1_139 q p)

@[reducible] noncomputable def ec95076_11931_1_162 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 30000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 30000) ec95076_11931_1_39) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 30000) ec95076_11931_1_39 (ec95076_11931_1_66 q p) (ec95076_11931_1_137 q p)

@[reducible] noncomputable def ec95076_11931_1_169 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 30000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 30000) ec95076_11931_1_42) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 30000) ec95076_11931_1_42 (ec95076_11931_1_71 q p) (ec95076_11931_1_162 q p)

@[reducible] noncomputable def ec95076_11931_1_178 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 30000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 30000) ec95076_11931_1_46) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 30000) ec95076_11931_1_46 (ec95076_11931_1_63 q p) (ec95076_11931_1_169 q p)

@[reducible] noncomputable def ec95076_11931_1_181 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 30000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 30000) ec95076_11931_1_49) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 30000) ec95076_11931_1_49 (ec95076_11931_1_18 q p) (ec95076_11931_1_178 q p)

@[reducible] noncomputable def ec95076_11931_1_183 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 30000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 30000) ec95076_11931_1_51) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 30000) ec95076_11931_1_51 ec95076_11931_1_89 (ec95076_11931_1_181 q p)

@[reducible] noncomputable def ec95076_11931_1_187 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 30000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 30000) ec95076_11931_1_54) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 30000) ec95076_11931_1_54 (ec95076_11931_1_116 q p) (ec95076_11931_1_183 q p)

@[reducible] noncomputable def ec95076_11931_1_189 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 30000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 30000) ec95076_11931_1_60) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 30000) ec95076_11931_1_60 (ec95076_11931_1_110 q p) (ec95076_11931_1_187 q p)

@[reducible] noncomputable def ec95076_11931_1_190 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 30000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 30000) ec95076_11931_1_68) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 30000) ec95076_11931_1_68 ec95076_11931_1_11 (ec95076_11931_1_189 q p)

@[reducible] noncomputable def ec95076_11931_1_191 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 30000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 30000) ec95076_11931_1_72) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 30000) ec95076_11931_1_72 ec95076_11931_1_12 (ec95076_11931_1_190 q p)

@[reducible] noncomputable def ec95076_11931_1_194 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 30000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 30000) ec95076_11931_1_73) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 30000) ec95076_11931_1_73 ec95076_11931_1_9 (ec95076_11931_1_191 q p)

@[reducible] noncomputable def ec95076_11931_1_195 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 30000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 30000) ec95076_11931_1_75) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 30000) ec95076_11931_1_75 ec95076_11931_1_13 (ec95076_11931_1_194 q p)

@[reducible] noncomputable def ec95076_11931_1_200 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 30000) ec95076_11931_1_76 (ec95076_11931_1_195 q p)

@[reducible] noncomputable def ec95076_11931_1_325 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_11931_1_107 q p

@[reducible] noncomputable def ec95076_11931_1_326 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_11931_1_69 q p

@[reducible] noncomputable def ec95076_11931_1_328 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_11931_1_112 q p

@[reducible] noncomputable def ec95076_11931_1_329 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_11931_1_119 q p

@[reducible] noncomputable def ec95076_11931_1_331 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_11931_1_145 q p

@[reducible] noncomputable def ec95076_12065_1_0 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10384) (nat_lit 1)

@[reducible] noncomputable def ec95076_12065_1_1 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) (nat_lit 1)

@[reducible] noncomputable def ec95076_12065_1_2 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 73248) (nat_lit 1)

@[reducible] noncomputable def ec95076_12065_1_3 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1956) (nat_lit 1)

@[reducible] noncomputable def ec95076_12065_1_4 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8532) (nat_lit 1)

@[reducible] noncomputable def ec95076_12065_1_5 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7312) (nat_lit 1)

@[reducible] noncomputable def ec95076_12065_1_7 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1764) (nat_lit 1)

@[reducible] noncomputable def ec95076_12065_1_8 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p

@[reducible] noncomputable def ec95076_12065_1_11 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 115605568) (nat_lit 1)

@[reducible] noncomputable def ec95076_12065_1_12 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2768900) (nat_lit 1)

@[reducible] noncomputable def ec95076_12065_1_13 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (nat_lit 1)

@[reducible] noncomputable def ec95076_12065_1_15 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 664613997892458157812832414654791680) (nat_lit 1)

@[reducible] noncomputable def ec95076_12065_1_16 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12259964326927113589125711584710181102159796136776302592) (nat_lit 1)

@[reducible] noncomputable def ec95076_12065_1_17 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2468) (nat_lit 1)

@[reducible] noncomputable def ec95076_12065_1_18 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3460) (nat_lit 1)

@[reducible] noncomputable def ec95076_12065_1_19 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (nat_lit 1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) (nat_lit 1)

@[reducible] noncomputable def ec95076_12065_1_20 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)

@[reducible] noncomputable def ec95076_12065_1_21 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7440) (nat_lit 1)

@[reducible] noncomputable def ec95076_12065_1_23 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) (nat_lit 1)

@[reducible] noncomputable def ec95076_12065_1_27 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9556) (nat_lit 1)

@[reducible] noncomputable def ec95076_12065_1_28 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3784) (nat_lit 1)

@[reducible] noncomputable def ec95076_12065_1_35 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8532) ec95076_12065_1_4

@[reducible] noncomputable def ec95076_12065_1_36 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2468) ec95076_12065_1_17

@[reducible] noncomputable def ec95076_12065_1_37 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7440) ec95076_12065_1_21

@[reducible] noncomputable def ec95076_12065_1_39 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3784) ec95076_12065_1_28

@[reducible] noncomputable def ec95076_12065_1_40 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) ec95076_12065_1_23

@[reducible] noncomputable def ec95076_12065_1_41 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9556) ec95076_12065_1_27

@[reducible] noncomputable def ec95076_12065_1_42 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 664613997892458157812832414654791680) ec95076_12065_1_15

@[reducible] noncomputable def ec95076_12065_1_43 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12259964326927113589125711584710181102159796136776302592) ec95076_12065_1_16

@[reducible] noncomputable def ec95076_12065_1_44 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec95076_12065_1_8 q p)

@[reducible] noncomputable def ec95076_12065_1_46 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2768900) ec95076_12065_1_12

@[reducible] noncomputable def ec95076_12065_1_47 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3460) ec95076_12065_1_18

@[reducible] noncomputable def ec95076_12065_1_49 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10384) ec95076_12065_1_0

@[reducible] noncomputable def ec95076_12065_1_50 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1764) ec95076_12065_1_7

@[reducible] noncomputable def ec95076_12065_1_51 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1956) ec95076_12065_1_3

@[reducible] noncomputable def ec95076_12065_1_52 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec95076_12065_1_20

@[reducible] noncomputable def ec95076_12065_1_55 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) ec95076_12065_1_1

@[reducible] noncomputable def ec95076_12065_1_56 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 115605568) ec95076_12065_1_11

@[reducible] noncomputable def ec95076_12065_1_57 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7312) ec95076_12065_1_5

@[reducible] noncomputable def ec95076_12065_1_58 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec95076_12065_1_13

@[reducible] noncomputable def ec95076_12065_1_59 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 73248) ec95076_12065_1_2

@[reducible] noncomputable def ec95076_12065_1_72 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec95076_12065_1_44 q p)

@[reducible] noncomputable def ec95076_12065_1_73 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2468) ec95076_12065_1_36

@[reducible] noncomputable def ec95076_12065_1_74 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7440) ec95076_12065_1_37

@[reducible] noncomputable def ec95076_12065_1_75 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10384) ec95076_12065_1_49

@[reducible] noncomputable def ec95076_12065_1_76 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) ec95076_12065_1_58 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec95076_12065_1_58) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) ec95076_12065_1_58

@[reducible] noncomputable def ec95076_12065_1_77 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) ec95076_12065_1_55

@[reducible] noncomputable def ec95076_12065_1_79 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3460) ec95076_12065_1_47

@[reducible] noncomputable def ec95076_12065_1_80 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec95076_12065_1_52

@[reducible] noncomputable def ec95076_12065_1_82 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 32) (ec95076_12065_1_44 q p)

@[reducible] noncomputable def ec95076_12065_1_83 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 664613997892458157812832414654791680) ec95076_12065_1_42

@[reducible] noncomputable def ec95076_12065_1_84 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9556) ec95076_12065_1_41

@[reducible] noncomputable def ec95076_12065_1_86 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1956) ec95076_12065_1_51

@[reducible] noncomputable def ec95076_12065_1_87 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 73248) ec95076_12065_1_59

@[reducible] noncomputable def ec95076_12065_1_88 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12259964326927113589125711584710181102159796136776302592) ec95076_12065_1_43

@[reducible] noncomputable def ec95076_12065_1_89 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec95076_12065_1_44 q p)

@[reducible] noncomputable def ec95076_12065_1_91 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8532) ec95076_12065_1_35

@[reducible] noncomputable def ec95076_12065_1_92 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1956) ec95076_12065_1_51 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1956) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1956) ec95076_12065_1_51) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1956) ec95076_12065_1_51

@[reducible] noncomputable def ec95076_12065_1_94 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec95076_12065_1_58

@[reducible] noncomputable def ec95076_12065_1_95 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7312) ec95076_12065_1_57

@[reducible] noncomputable def ec95076_12065_1_96 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 115605568) ec95076_12065_1_56

@[reducible] noncomputable def ec95076_12065_1_97 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1764) ec95076_12065_1_50

@[reducible] noncomputable def ec95076_12065_1_98 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3784) ec95076_12065_1_39

@[reducible] noncomputable def ec95076_12065_1_135 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10384) ec95076_12065_1_75

@[reducible] noncomputable def ec95076_12065_1_139 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9556) ec95076_12065_1_84

@[reducible] noncomputable def ec95076_12065_1_147 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 664613997892458157812832414654791680) ec95076_12065_1_83

@[reducible] noncomputable def ec95076_12065_1_158 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) ec95076_12065_1_94 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec95076_12065_1_94

@[reducible] noncomputable def ec95076_12065_1_161 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1956) ec95076_12065_1_86 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1956) ec95076_12065_1_86

@[reducible] noncomputable def ec95076_12065_1_165 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2468) ec95076_12065_1_73

@[reducible] noncomputable def ec95076_12065_1_178 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3460) ec95076_12065_1_79

@[reducible] noncomputable def ec95076_12065_1_189 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 73248) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 73248) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 73248) (nat_lit 1) ec95076_12065_1_61 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 73248))

@[reducible] noncomputable def ec95076_12065_1_195 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10384) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10384) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 10384) (nat_lit 1) ec95076_12065_1_61 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 10384))

@[reducible] noncomputable def ec95076_12065_1_197 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1764) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1764) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1764) (nat_lit 1) ec95076_12065_1_61 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1764))

@[reducible] noncomputable def ec95076_12065_1_199 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3460) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3460) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3460) (nat_lit 1) ec95076_12065_1_61 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3460))

@[reducible] noncomputable def ec95076_12065_1_205 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 664613997892458157812832414654791680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 664613997892458157812832414654791680) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 664613997892458157812832414654791680) (nat_lit 1) ec95076_12065_1_61 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 664613997892458157812832414654791680))

@[reducible] noncomputable def ec95076_12065_1_206 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12259964326927113589125711584710181102159796136776302592) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12259964326927113589125711584710181102159796136776302592) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12259964326927113589125711584710181102159796136776302592) (nat_lit 1) ec95076_12065_1_61 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12259964326927113589125711584710181102159796136776302592))

@[reducible] noncomputable def ec95076_12065_1_208 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10384) ec95076_12065_1_135

@[reducible] noncomputable def ec95076_12065_1_213 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (nat_lit 1)) :=
  ec95076_12065_1_19 ec95076_12065_1_61 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16))

@[reducible] noncomputable def ec95076_12065_1_215 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2768900) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2768900) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2768900) (nat_lit 1) ec95076_12065_1_61 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2768900))

@[reducible] noncomputable def ec95076_12065_1_219 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7312) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7312) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7312) (nat_lit 1) ec95076_12065_1_61 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 7312))

@[reducible] noncomputable def ec95076_12065_1_223 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2468) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2468) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2468) (nat_lit 1) ec95076_12065_1_61 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2468))

@[reducible] noncomputable def ec95076_12065_1_226 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5776) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5776) (nat_lit 1) ec95076_12065_1_61 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5776))

@[reducible] noncomputable def ec95076_12065_1_228 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40004) (nat_lit 1) ec95076_12065_1_61 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40004))

@[reducible] noncomputable def ec95076_12065_1_229 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (nat_lit 1) ec95076_12065_1_61 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

@[reducible] noncomputable def ec95076_12065_1_230 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1956) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1956) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1956) (nat_lit 1) ec95076_12065_1_61 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1956))

@[reducible] noncomputable def ec95076_12065_1_234 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 115605568) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 115605568) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 115605568) (nat_lit 1) ec95076_12065_1_61 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 115605568))

@[reducible] noncomputable def ec95076_12065_1_242 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3784) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3784) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3784) (nat_lit 1) ec95076_12065_1_61 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3784))

@[reducible] noncomputable def ec95076_12065_1_243 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7440) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7440) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7440) (nat_lit 1) ec95076_12065_1_61 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 7440))

@[reducible] noncomputable def ec95076_12065_1_295 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10384) ec95076_12065_1_208

@[reducible] noncomputable def ec95076_12065_1_321 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Nat → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_254 (ec95076_12065_1_8 q p)

@[reducible] noncomputable def ec95076_12065_1_325 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10384) ec95076_12065_1_295

@[reducible] noncomputable def ec95076_12065_1_331 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10384) ec95076_12065_1_325

@[reducible] noncomputable def ec95076_12065_1_344 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10384) ec95076_12065_1_331

@[reducible] noncomputable def ec95076_12065_1_351 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2468) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2468) ec95076_12065_1_17) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2468) ec95076_12065_1_17 ec95076_12065_1_33 ec95076_12065_1_223

@[reducible] noncomputable def ec95076_12065_1_352 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_321 q p ec95076_12065_1_38

@[reducible] noncomputable def ec95076_12065_1_353 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_321 q p ec95076_12065_1_48

@[reducible] noncomputable def ec95076_12065_1_355 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7312) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7312) ec95076_12065_1_5) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7312) ec95076_12065_1_5 ec95076_12065_1_30 ec95076_12065_1_219

@[reducible] noncomputable def ec95076_12065_1_356 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_321 q p ec95076_12065_1_45

@[reducible] noncomputable def ec95076_12065_1_357 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10384) ec95076_12065_1_344

@[reducible] noncomputable def ec95076_12065_1_360 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec95076_12065_1_353 q p)

@[reducible] noncomputable def ec95076_12065_1_361 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec95076_12065_1_352 q p)

@[reducible] noncomputable def ec95076_12065_1_362 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec95076_12065_1_356 q p)

@[reducible] noncomputable def ec95076_12065_1_365 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @Inv.inv Real Real.instInv (ec95076_12065_1_353 q p)

@[reducible] noncomputable def ec95076_12065_1_372 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10384) ec95076_12065_1_357

@[reducible] noncomputable def ec95076_12065_1_373 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 8) (ec95076_12065_1_362 q p)

@[reducible] noncomputable def ec95076_12065_1_374 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec95076_12065_1_360 q p)

@[reducible] noncomputable def ec95076_12065_1_375 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3460) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3460) ec95076_12065_1_18) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3460) ec95076_12065_1_18 ec95076_12065_1_129 ec95076_12065_1_199

@[reducible] noncomputable def ec95076_12065_1_377 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 16) (ec95076_12065_1_361 q p)

@[reducible] noncomputable def ec95076_12065_1_378 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec95076_12065_1_365 q p)

@[reducible] noncomputable def ec95076_12065_1_380 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18446744073709551616) (ec95076_12065_1_365 q p)

@[reducible] noncomputable def ec95076_12065_1_390 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10384) ec95076_12065_1_372

@[reducible] noncomputable def ec95076_12065_1_394 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec95076_12065_1_378 q p)

@[reducible] noncomputable def ec95076_12065_1_398 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec95076_12065_1_61 (ec95076_12065_1_352 q p)

@[reducible] noncomputable def ec95076_12065_1_425 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9556) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9556) (nat_lit 1)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9556) (nat_lit 1) (ec95076_12065_1_378 q p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 9556))

@[reducible] noncomputable def ec95076_12065_1_433 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8532) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8532) (nat_lit 1)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8532) (nat_lit 1) (ec95076_12065_1_378 q p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8532))

@[reducible] noncomputable def ec95076_12065_1_438 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2468) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2468) ec95076_12065_1_36) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2468) ec95076_12065_1_36 ec95076_12065_1_32 ec95076_12065_1_351

@[reducible] noncomputable def ec95076_12065_1_443 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7312) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7312) ec95076_12065_1_57) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7312) ec95076_12065_1_57 ec95076_12065_1_34 ec95076_12065_1_355

@[reducible] noncomputable def ec95076_12065_1_453 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_85 ec95076_12065_1_61 (ec95076_12065_1_352 q p)

@[reducible] noncomputable def ec95076_12065_1_459 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18446744073709551616) (ec95076_12065_1_453 q p)

@[reducible] noncomputable def ec95076_12065_1_462 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec95076_12065_1_453 q p)

@[reducible] noncomputable def ec95076_12065_1_464 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2768900) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2768900) ec95076_12065_1_12) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2768900) ec95076_12065_1_12 (ec95076_12065_1_352 q p) ec95076_12065_1_215

@[reducible] noncomputable def ec95076_12065_1_466 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10384) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10384) ec95076_12065_1_0) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 10384) ec95076_12065_1_0 ec95076_12065_1_358 ec95076_12065_1_195

@[reducible] noncomputable def ec95076_12065_1_468 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5776) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) ec95076_12065_1_1) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5776) ec95076_12065_1_1 ec95076_12065_1_358 ec95076_12065_1_226

@[reducible] noncomputable def ec95076_12065_1_470 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 73248) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 73248) ec95076_12065_1_2) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 73248) ec95076_12065_1_2 (ec95076_12065_1_360 q p) ec95076_12065_1_189

@[reducible] noncomputable def ec95076_12065_1_471 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3784) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3784) ec95076_12065_1_28) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3784) ec95076_12065_1_28 (ec95076_12065_1_361 q p) ec95076_12065_1_242

@[reducible] noncomputable def ec95076_12065_1_472 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 115605568) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 115605568) ec95076_12065_1_11) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 115605568) ec95076_12065_1_11 (ec95076_12065_1_361 q p) ec95076_12065_1_234

@[reducible] noncomputable def ec95076_12065_1_473 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) ec95076_12065_1_13 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec95076_12065_1_13) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) ec95076_12065_1_13 (ec95076_12065_1_453 q p)

@[reducible] noncomputable def ec95076_12065_1_474 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7440) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7440) ec95076_12065_1_21) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7440) ec95076_12065_1_21 (ec95076_12065_1_362 q p) ec95076_12065_1_243

@[reducible] noncomputable def ec95076_12065_1_485 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7312) ec95076_12065_1_95 ec95076_12065_1_443

@[reducible] noncomputable def ec95076_12065_1_489 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9556) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9556) ec95076_12065_1_27) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9556) ec95076_12065_1_27 ec95076_12065_1_61 (ec95076_12065_1_425 q p)

@[reducible] noncomputable def ec95076_12065_1_491 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8532) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8532) ec95076_12065_1_4) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8532) ec95076_12065_1_4 ec95076_12065_1_61 (ec95076_12065_1_433 q p)

@[reducible] noncomputable def ec95076_12065_1_495 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2768900) ec95076_12065_1_46 (ec95076_12065_1_464 q p)

@[reducible] noncomputable def ec95076_12065_1_502 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2468) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2468) ec95076_12065_1_73) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2468) ec95076_12065_1_73 ec95076_12065_1_30 ec95076_12065_1_438

@[reducible] noncomputable def ec95076_12065_1_512 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5776) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) ec95076_12065_1_55) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5776) ec95076_12065_1_55 ec95076_12065_1_34 ec95076_12065_1_468

@[reducible] noncomputable def ec95076_12065_1_514 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12259964326927113589125711584710181102159796136776302592) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12259964326927113589125711584710181102159796136776302592) ec95076_12065_1_16) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12259964326927113589125711584710181102159796136776302592) ec95076_12065_1_16 (ec95076_12065_1_453 q p) ec95076_12065_1_206

@[reducible] noncomputable def ec95076_12065_1_516 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec95076_12065_1_20) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) ec95076_12065_1_20 (ec95076_12065_1_453 q p) ec95076_12065_1_229

@[reducible] noncomputable def ec95076_12065_1_518 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec95076_12065_1_13) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_473 q p ec95076_12065_1_213

@[reducible] noncomputable def ec95076_12065_1_519 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec95076_12065_1_378 q p) ec95076_12065_1_369

@[reducible] noncomputable def ec95076_12065_1_521 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3784) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3784) ec95076_12065_1_39) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3784) ec95076_12065_1_39 (ec95076_12065_1_44 q p) (ec95076_12065_1_471 q p)

@[reducible] noncomputable def ec95076_12065_1_523 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7440) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7440) ec95076_12065_1_37) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7440) ec95076_12065_1_37 (ec95076_12065_1_44 q p) (ec95076_12065_1_474 q p)

@[reducible] noncomputable def ec95076_12065_1_524 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 73248) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 73248) ec95076_12065_1_59) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 73248) ec95076_12065_1_59 (ec95076_12065_1_44 q p) (ec95076_12065_1_470 q p)

@[reducible] noncomputable def ec95076_12065_1_528 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) ec95076_12065_1_23) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40004) ec95076_12065_1_23 ec95076_12065_1_465 ec95076_12065_1_228

@[reducible] noncomputable def ec95076_12065_1_530 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3460) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3460) ec95076_12065_1_47) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3460) ec95076_12065_1_47 ec95076_12065_1_358 ec95076_12065_1_375

@[reducible] noncomputable def ec95076_12065_1_531 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1956) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1956) ec95076_12065_1_3) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1956) ec95076_12065_1_3 ec95076_12065_1_475 ec95076_12065_1_230

@[reducible] noncomputable def ec95076_12065_1_533 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2468) ec95076_12065_1_165 ec95076_12065_1_502

@[reducible] noncomputable def ec95076_12065_1_538 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9556) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9556) ec95076_12065_1_41) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9556) ec95076_12065_1_41 ec95076_12065_1_129 (ec95076_12065_1_489 q p)

@[reducible] noncomputable def ec95076_12065_1_545 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec95076_12065_1_453 q p) (ec95076_12065_1_365 q p)

@[reducible] noncomputable def ec95076_12065_1_547 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5776) ec95076_12065_1_77 ec95076_12065_1_512

@[reducible] noncomputable def ec95076_12065_1_555 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40004) ec95076_12065_1_40 ec95076_12065_1_528

@[reducible] noncomputable def ec95076_12065_1_556 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3784) ec95076_12065_1_98 (ec95076_12065_1_521 q p)

@[reducible] noncomputable def ec95076_12065_1_561 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 73248) ec95076_12065_1_87 (ec95076_12065_1_524 q p)

@[reducible] noncomputable def ec95076_12065_1_571 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7440) ec95076_12065_1_74 (ec95076_12065_1_523 q p)

@[reducible] noncomputable def ec95076_12065_1_585 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_85 (ec95076_12065_1_453 q p) (ec95076_12065_1_365 q p)

@[reducible] noncomputable def ec95076_12065_1_588 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1956) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1956) ec95076_12065_1_51) :=
  ec95076_12065_1_92 ec95076_12065_1_33 ec95076_12065_1_531

@[reducible] noncomputable def ec95076_12065_1_589 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 115605568) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 115605568) ec95076_12065_1_56) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 115605568) ec95076_12065_1_56 (ec95076_12065_1_352 q p) (ec95076_12065_1_472 q p)

@[reducible] noncomputable def ec95076_12065_1_590 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec95076_12065_1_585 q p)

@[reducible] noncomputable def ec95076_12065_1_591 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1956) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1956) ec95076_12065_1_51) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_92 (ec95076_12065_1_44 q p) ec95076_12065_1_531

@[reducible] noncomputable def ec95076_12065_1_592 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10384) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10384) ec95076_12065_1_49) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 10384) ec95076_12065_1_49 (ec95076_12065_1_361 q p) ec95076_12065_1_466

@[reducible] noncomputable def ec95076_12065_1_593 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 8) (ec95076_12065_1_590 q p)

@[reducible] noncomputable def ec95076_12065_1_594 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (nat_lit 1)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_19 (ec95076_12065_1_585 q p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16))

@[reducible] noncomputable def ec95076_12065_1_597 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8532) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8532) ec95076_12065_1_35) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8532) ec95076_12065_1_35 (ec95076_12065_1_360 q p) (ec95076_12065_1_491 q p)

@[reducible] noncomputable def ec95076_12065_1_601 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 115605568) ec95076_12065_1_96 (ec95076_12065_1_589 q p)

@[reducible] noncomputable def ec95076_12065_1_602 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  ec95076_12065_1_161 ec95076_12065_1_588

@[reducible] noncomputable def ec95076_12065_1_613 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_161 (ec95076_12065_1_591 q p)

@[reducible] noncomputable def ec95076_12065_1_622 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec95076_12065_1_52) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) ec95076_12065_1_52 (ec95076_12065_1_352 q p) (ec95076_12065_1_516 q p)

@[reducible] noncomputable def ec95076_12065_1_623 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec95076_12065_1_58) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_76 (ec95076_12065_1_352 q p) (ec95076_12065_1_518 q p)

@[reducible] noncomputable def ec95076_12065_1_629 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8532) ec95076_12065_1_91 (ec95076_12065_1_597 q p)

@[reducible] noncomputable def ec95076_12065_1_630 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 664613997892458157812832414654791680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 664613997892458157812832414654791680) ec95076_12065_1_15) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 664613997892458157812832414654791680) ec95076_12065_1_15 (ec95076_12065_1_585 q p) ec95076_12065_1_205

@[reducible] noncomputable def ec95076_12065_1_636 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12259964326927113589125711584710181102159796136776302592) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12259964326927113589125711584710181102159796136776302592) ec95076_12065_1_43) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12259964326927113589125711584710181102159796136776302592) ec95076_12065_1_43 (ec95076_12065_1_365 q p) (ec95076_12065_1_514 q p)

@[reducible] noncomputable def ec95076_12065_1_640 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1764) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1764) ec95076_12065_1_7) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1764) ec95076_12065_1_7 (ec95076_12065_1_590 q p) ec95076_12065_1_197

@[reducible] noncomputable def ec95076_12065_1_650 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec95076_12065_1_80 (ec95076_12065_1_622 q p)

@[reducible] noncomputable def ec95076_12065_1_652 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_158 (ec95076_12065_1_623 q p)

@[reducible] noncomputable def ec95076_12065_1_654 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9556) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9556) ec95076_12065_1_84) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9556) ec95076_12065_1_84 ec95076_12065_1_358 (ec95076_12065_1_538 q p)

@[reducible] noncomputable def ec95076_12065_1_660 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12259964326927113589125711584710181102159796136776302592) ec95076_12065_1_88 (ec95076_12065_1_636 q p)

@[reducible] noncomputable def ec95076_12065_1_673 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9556) ec95076_12065_1_139 (ec95076_12065_1_654 q p)

@[reducible] noncomputable def ec95076_12065_1_687 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec95076_12065_1_13) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_473 q p (ec95076_12065_1_594 q p)

@[reducible] noncomputable def ec95076_12065_1_690 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1764) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1764) ec95076_12065_1_50) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1764) ec95076_12065_1_50 (ec95076_12065_1_362 q p) (ec95076_12065_1_640 q p)

@[reducible] noncomputable def ec95076_12065_1_691 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10384) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10384) ec95076_12065_1_75) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 10384) ec95076_12065_1_75 ec95076_12065_1_475 (ec95076_12065_1_592 q p)

@[reducible] noncomputable def ec95076_12065_1_695 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1764) ec95076_12065_1_97 (ec95076_12065_1_690 q p)

@[reducible] noncomputable def ec95076_12065_1_696 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 664613997892458157812832414654791680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 664613997892458157812832414654791680) ec95076_12065_1_42) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 664613997892458157812832414654791680) ec95076_12065_1_42 (ec95076_12065_1_453 q p) (ec95076_12065_1_630 q p)

@[reducible] noncomputable def ec95076_12065_1_701 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3460) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3460) ec95076_12065_1_79) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3460) ec95076_12065_1_79 (ec95076_12065_1_590 q p) ec95076_12065_1_530

@[reducible] noncomputable def ec95076_12065_1_704 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec95076_12065_1_58) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_76 (ec95076_12065_1_365 q p) (ec95076_12065_1_687 q p)

@[reducible] noncomputable def ec95076_12065_1_709 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3460) ec95076_12065_1_178 (ec95076_12065_1_701 q p)

@[reducible] noncomputable def ec95076_12065_1_717 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_158 (ec95076_12065_1_704 q p)

@[reducible] noncomputable def ec95076_12065_1_720 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 664613997892458157812832414654791680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 664613997892458157812832414654791680) ec95076_12065_1_83) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 664613997892458157812832414654791680) ec95076_12065_1_83 (ec95076_12065_1_365 q p) (ec95076_12065_1_696 q p)

@[reducible] noncomputable def ec95076_12065_1_726 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 664613997892458157812832414654791680) ec95076_12065_1_147 (ec95076_12065_1_720 q p)

@[reducible] noncomputable def ec95076_12065_1_741 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10384) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10384) ec95076_12065_1_135) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 10384) ec95076_12065_1_135 (ec95076_12065_1_590 q p) (ec95076_12065_1_691 q p)

@[reducible] noncomputable def ec95076_12065_1_749 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10384) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10384) ec95076_12065_1_208) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 10384) ec95076_12065_1_208 (ec95076_12065_1_462 q p) (ec95076_12065_1_741 q p)

@[reducible] noncomputable def ec95076_12065_1_756 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10384) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10384) ec95076_12065_1_295) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 10384) ec95076_12065_1_295 ec95076_12065_1_33 (ec95076_12065_1_749 q p)

@[reducible] noncomputable def ec95076_12065_1_761 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10384) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10384) ec95076_12065_1_325) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 10384) ec95076_12065_1_325 (ec95076_12065_1_362 q p) (ec95076_12065_1_756 q p)

@[reducible] noncomputable def ec95076_12065_1_764 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10384) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10384) ec95076_12065_1_331) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 10384) ec95076_12065_1_331 ec95076_12065_1_32 (ec95076_12065_1_761 q p)

@[reducible] noncomputable def ec95076_12065_1_769 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10384) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10384) ec95076_12065_1_344) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 10384) ec95076_12065_1_344 (ec95076_12065_1_44 q p) (ec95076_12065_1_764 q p)

@[reducible] noncomputable def ec95076_12065_1_772 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10384) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10384) ec95076_12065_1_357) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 10384) ec95076_12065_1_357 ec95076_12065_1_30 (ec95076_12065_1_769 q p)

@[reducible] noncomputable def ec95076_12065_1_778 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10384) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10384) ec95076_12065_1_372) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 10384) ec95076_12065_1_372 ec95076_12065_1_34 (ec95076_12065_1_772 q p)

@[reducible] noncomputable def ec95076_12065_1_784 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 10384) ec95076_12065_1_390 (ec95076_12065_1_778 q p)

@[reducible] noncomputable def ec95076_12065_1_929 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_585 q p

@[reducible] noncomputable def ec95076_12065_1_930 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_356 q p

@[reducible] noncomputable def ec95076_12065_1_933 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_726 q p

@[reducible] noncomputable def ec95076_12065_1_936 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec95076_12065_1_13) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_687 q p

@[reducible] noncomputable def ec95076_12065_1_940 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_593 q p

@[reducible] noncomputable def ec95076_12065_1_942 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_717 q p

@[reducible] noncomputable def ec95076_12065_1_943 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_545 q p

@[reducible] noncomputable def ec95076_12065_1_945 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_660 q p

@[reducible] noncomputable def ec95076_12065_1_946 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_695 q p

@[reducible] noncomputable def ec95076_12065_1_947 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 664613997892458157812832414654791680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 664613997892458157812832414654791680) ec95076_12065_1_15) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_630 q p

@[reducible] noncomputable def ec95076_12065_1_962 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_365 q p

@[reducible] noncomputable def ec95076_12065_1_964 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_709 q p

@[reducible] noncomputable def ec95076_12065_1_965 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_590 q p

@[reducible] noncomputable def ec95076_12065_1_966 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_459 q p

@[reducible] noncomputable def ec95076_12065_1_971 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_453 q p

@[reducible] noncomputable def ec95076_12065_1_972 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_362 q p

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Resonance_Tangent_Grades
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.rigid_neBot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.instFintypeBin _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.instInhabitedBin _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instIsFiniteMeasurePlaneAngular _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Graded congruence

`Deep p x f` says all lanes of the formal vector `x` have depth `f` (units c).

Two useful families of such predicates:
* `High p x S`: depth at least B⁴ on S.
* `l.Tight i x S`: depth at least the affine function for tangent `l`
  in degree `i`, plus precision ζ off S. In particular `S = Set.univ`
  gives the graded component and `S = ∅` its negligible subspace.

We never form quotient rings or actual spectra. Instead use congruence
`l.Cong i x y` in the graded component modulo negligible vectors. Track
possible shallowness via `S`: multiplication adds these sets; `High` allows
cutting them down, sometimes to `∅`, by the maximum rule.
-/

section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent
open OAI.NumberTheory.Transcendence.Tensor (Plane)

open Probes (Depth)

variable {q : ℕ} {p : Params q} {l : Tangent p p.psi} {E : Type} {D : Depth q E}
  {n : ℕ}

/-- Depth in units of `c` on every lane. -/
def Deep (p : Params q) (x : Vec D n) (f : Plane → ℝ) : Prop :=
  ∀ a, D.Has (x a) (fun P => p.c * f P)

variable {x y z : Vec D n} {f g : Plane → ℝ}

namespace Deep

theorem bot : Deep p x 0 := by
  simpa only [Deep, Pi.zero_apply, mul_zero] using! fun a => D.bottom (x a)

theorem mono (hx : Deep p x f) (h : ∀ P, g P ≤ f P) : Deep p x g :=
  fun a => (hx a).mono fun P => mul_le_mul_of_nonneg_left (h P) p.c_pos.le

theorem sup (hx : Deep p x f) (hx' : Deep p x g) :
    Deep p x (fun P => max (f P) (g P)) :=
  fun a => ((hx a).sup (hx' a)).mono fun _ =>
    (mul_max_of_nonneg _ _ p.c_pos.le).le

end Deep

/-- Depth threshold for `High`. -/
def cap (p : Params q) (S : Set Plane) : Plane → ℝ :=
  S.indicator fun _ => p.B ^ 4

/-- High depth on `S`. -/
abbrev High (p : Params q) (x : Vec D n) (S : Set Plane) : Prop :=
  Deep p x (cap p S)

variable {S T U : Set Plane} {P : Plane}

theorem cap_on (h : P ∈ S) : cap p S P = p.B ^ 4 :=
  Set.indicator_of_mem h _

theorem cap_off (h : P ∉ S) : cap p S P = 0 :=
  Set.indicator_of_notMem h _

theorem cap_nonneg : 0 ≤ cap p S P := by
  by_cases h : P ∈ S
  · rw [cap_on h]; positivity
  · exact (cap_off h).ge

theorem Deep.high (hx : Deep p x f) (h : ∀ P ∈ S, p.B ^ 4 ≤ f P) : High p x S := by
  refine (hx.sup bot).mono fun P => ?_
  by_cases hs : P ∈ S
  · rw [cap_on hs]
    exact le_max_of_le_left (h P hs)
  · rw [cap_off hs]
    exact le_max_right _ _

open scoped Classical in
/-- Depth threshold for `Tight`. -/
def ask (l : Tangent p p.psi) (i : ℕ) (S : Set Plane) (P : Plane) : ℝ :=
  if P ∈ S then l.aff i P else l.aff i P + p.zeta

/-- Meets the affine bound everywhere, with an extra precision margin off `S`. -/
abbrev Tight (l : Tangent p p.psi) (i : ℕ) (x : Vec D n) (S : Set Plane) : Prop :=
  Deep p x (l.ask i S)

variable {i j : ℕ}

theorem ask_on (h : P ∈ S) : l.ask i S P = l.aff i P := ite_eq_left h

theorem ask_le : l.ask i S P ≤ l.aff i P + p.zeta := by
  unfold ask
  split
  · exact le_add_of_nonneg_right p.zeta_pos.le
  · exact le_rfl

/-- Both in the graded component and equal there modulo negligible vectors. -/
structure Cong (l : Tangent p p.psi) (i : ℕ) (x y : Vec D n) : Prop where
  grade : l.Tight i x Set.univ
  err : l.Tight i (x - y) ∅

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Resonance_Tangent_Split
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.rigid_neBot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instIsFiniteMeasurePlaneAngular _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instAlgebra _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Local representatives

We use a fixed symbolic split per genuine vector and degree. The local part
`l.rep` obeys the graded bound when the vector is ready (has depth both
at the common wall and at the curved profile on the band). More precisely
it is tight on the zone, by `locate`. The `l.rem` remainder has high depth
on the wider strip.

Additionally, we arrange that both pieces preserve any bin wall bound
(of a particular form; there are only finitely many bins). This is used
in the multiplication argument.
-/

section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent
open OAI.NumberTheory.Transcendence.Tensor (Plane)

open Probes (Depth)

variable {q : ℕ} {p : Params q} {l : Tangent p p.psi} {E : Type} {D : Depth q E}
  {n : ℕ}

/-- Interpret genuine vectors. -/
def lift (D : Depth q E) : Sig n E (ZMod q) →+* Vec D n :=
  D.ι.toRingHom.compLeft (Fin n)

/-- Degree in range, with wall and band bounds as needed for localization. -/
structure Ready (p : Params q) (D : Depth q E) (i : ℕ) (x : Sig n E (ZMod q)) : Prop where
  pos : 1 ≤ i
  le : i ≤ p.k
  profile : ∃ f, Deep p (lift D x) f ∧
    (∀ P : Plane, p.W * max 0 (-p.T * P 0 - P 1) ≤ f P) ∧
    ∀ P : Plane, P 0 / i ∈ Set.Icc (1 + p.eta / 2) (q - p.eta / 2) →
      i * p.psi (P 0 / i) ≤ f P

/-- Off sector and sufficiently far from zero, the bin wall gives high depth. -/
def off (b : p.Bin) : Set Plane :=
  {P | P ∉ b.sector ∧ p.B ^ 4 ≤ p.W * ‖P‖}

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent
end
end
end


