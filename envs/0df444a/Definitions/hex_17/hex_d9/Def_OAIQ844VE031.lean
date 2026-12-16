-- Prove2me | Definitions.hex_17.hex_d9.Def_OAIQ844VE031
-- name    : OAIQ844VE031
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T16:55:36.607076+00:00
-- url     : https://prove2.me/theorems/17d915a8-cce5-5b50-933d-386f3358c184
-- title:
--   Definitions bundle OAIQ844VE031 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 423 declarations of OpenAI's Lean: 326 definitions, 2 inductive types or structures and 95 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1120_1_109`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1120_1_110`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1120_1_12`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1120_1_125`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1120_1_131`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1120_1_132`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1120_1_134`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1120_1_136`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1120_1_14`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1120_1_143`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1120_1_15`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1120_1_16`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1120_1_17`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1120_1_191`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1120_1_192`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1120_1_221`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1120_1_227`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1120_1_36`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1120_1_56`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1120_1_57`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1120_1_97`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1298_1_125`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1298_1_223`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1298_1_33`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1298_1_34`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1298_1_35`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1298_1_359`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1298_1_36`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1298_1_37`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1298_1_390`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1298_1_4`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1298_1_402`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1298_1_408`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1298_1_411`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1298_1_463`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_944_1_1`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_944_1_105`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_944_1_106`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_944_1_96`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_1669_1_108` and 288 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Jacobian_ChartCertificate`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/ChartCertificate.lean), [`EffectiveVojta_Jacobian_SingleTargetGluing`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/SingleTargetGluing.lean), [`EffectiveVojta_Jacobian_WittLengthThreshold`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/WittLengthThreshold.lean), [`Transcendence_Arith_Scl_Rules`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Arith/Scl/Rules.lean), [`Vojta_Geometry_JetCounting_DimensionEstimate`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Vojta/Geometry/JetCounting/DimensionEstimate.lean), [`Vojta_Geometry_JetCounting_ExponentialMoment`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Vojta/Geometry/JetCounting/ExponentialMoment.lean), [`Vojta_Geometry_JetCounting_SimplexConcentration`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Vojta/Geometry/JetCounting/SimplexConcentration.lean), [`Vojta_Geometry_JetCounting_TypicalMonomials`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Vojta/Geometry/JetCounting/TypicalMonomials.lean), [`Vojta_Geometry_JetCounting_UniformConcentration`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Vojta/Geometry/JetCounting/UniformConcentration.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE000`, `OAIQ844VE007`, `OAIQ844VE008`, `OAIQ844VE009`, `OAIQ844VE010`, `OAIQ844VE011` and `OAIQ844VE012` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE056`, `OAIQ844VE057`, `OAIQ844VE058`, `OAIQ844VE059`, `OAIQ844VE060`, `OAIQ844VE061`, `OAIQ844VE062`, `OAIQ844VE063`, `OAIQ844VE064`, `OAIQ844VE065`, `OAIQ844VE066`, `OAIQ844VE068`, `OAIQ844VE069`, `OAIQ844VE070`, `OAIQ844VE071` and `OAIQ844VE072`.
-- source:
--   OpenAI, Vojta's conjecture and strong Bombieri-Lang, OpenAI Math Release, December 11, 2026, https://github.com/openai/math (result family 383; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/NumberTheory at commit 0a7d702

import Lean
import Mathlib.Algebra.Algebra.Operations
import Mathlib.Algebra.CharP.Defs
import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Division
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Ring.TransferInstance
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.Analysis.Normed.Field.WithAbs
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.RCLike.Extend
import Mathlib.Analysis.SpecialFunctions.Exp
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
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Real.Basic
import Mathlib.Data.Sym.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Perfect
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Gershgorin
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.LinearAlgebra.TensorProduct.Basic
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
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.Order.Filter.AtTopBot.Basic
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
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.RingTheory.Finiteness.Subalgebra
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.MvPolynomial.Expand
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RamificationInertia.Ramification
import Mathlib.RingTheory.WittVector.Identities
import Mathlib.RingTheory.WittVector.Teichmuller
import Mathlib.RingTheory.WittVector.Truncated
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_76.hex_27.Def_OAIQ844VE000
import Definitions.hex_fb.hex_1c.Def_OAIQ844VE007
import Definitions.hex_23.hex_da.Def_OAIQ844VE008
import Definitions.hex_fc.hex_0e.Def_OAIQ844VE009
import Definitions.hex_69.hex_ad.Def_OAIQ844VE010
import Definitions.hex_70.hex_6c.Def_OAIQ844VE011
import Definitions.hex_07.hex_bf.Def_OAIQ844VE012

section
-- module Solutions.OAIQ844VE.Vojta_Geometry_JetCounting_TypicalMonomials
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Long jets: concentration + dimension count (statement)

For transformations of the positive-slot polynomials as below, construct a
nonzero simultaneous *image*, with typical monomials and low-cost coefficients
in every chart. Two key estimates:

* Concentration of row weights about a common value `D` on an energy simplex,
  with high moments controlling also the energy slack
  (cf. Main, lem:row-weights). We use energy `(2j-1)p^j`.
* Slow dimension growth for coefficients of bounded cost. Typical coordinates
  hence give large finite-dimensional spaces almost invariant under elementary
  transforms: the cost per output coefficient is small on typical monomials
  and the high moment controls the tail.

This module states a shared linear-algebra construction assuming the elementary
transition estimates; establishing those estimates and supplying the relevant
determinant twist are separate tasks.
-/

section
noncomputable section
namespace OAI.NumberTheory.Vojta.Geometry.Jacobian.Count

open MvPolynomial

variable (k : Type) [Field k] {R : Type} [CommRing R] [Algebra k R]

variable {I : Type} {m : ℕ}

variable [Fintype I]

/-- Elementary transformation (e.g. coordinate change, with an appropriate
twist already applied). -/
structure Move (S : Finset R) (p : ℕ) (D H : ℝ)
    (t : Module.End R (MvPolynomial (I × Fin m) R)) : Prop where
  inj : Function.Injective t
  energy (e f : Exps I m) (hf : f ∈ (t (monomial e 1)).support) :
    shiftEn p f ≤ shiftEn p e
  coeff_mem (e f : Exps I m) :
    (t (monomial e 1)).coeff f ∈ cost k S
      (H * (dev p D e + dev p D f + (shiftEn p e - shiftEn p f)))

/-- Small polynomials. -/
structure Typical (S : Finset R) (p : ℕ) (D δ : ℝ)
    (g : MvPolynomial (I × Fin m) R) : Prop where
  wt (e : Exps I m) (he : e ∈ g.support) (i : I) : |rowWt p i e - D| ≤ δ * D
  coeff_mem (e : Exps I m) : g.coeff e ∈ cost k S (δ * D)

/-- Simultaneous small image at one scale, for a bounded number of charts,
coeff generators, and elementary transformations in each path. -/
def AtScale (I : Type) [Fintype I] (m p : ℕ) (D : ℝ) (L : ℕ) (H δ : ℝ) : Prop :=
  ∀ (k : Type) [Field k] {R : Type} [CommRing R] [Nontrivial R] [Algebra k R]
    (S : Finset R) (_ : S.card ≤ L) {A : Type} [Fintype A] (_ : Fintype.card A ≤ L)
    (path : A → List (Module.End R (MvPolynomial (I × Fin m) R)))
    (_ : ∀ a, (path a).length ≤ L)
    (_ : ∀ a t, t ∈ path a → Move k S p D H t),
    ∃ f : MvPolynomial (I × Fin m) R, f ≠ 0 ∧ Typical k S p D δ f ∧
      ∀ a, ∃ g, Typical k S p D δ g ∧ (path a).prod g = f

end OAI.NumberTheory.Vojta.Geometry.Jacobian.Count
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Arith_Scl_Rules
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions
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

theorem sub_rule (x y : ℝ) : x - y = x +ₗ (-ₗ y) := sub_eq_add_neg x y

theorem abs_rules (b : Bool) (x : ℝ) :
    0 ≤ |x| ∧ x ≤ |x| ∧ (-ₗ x) ≤ |x| ∧
    (0 ≤ x → |x| = x) ∧ (x ≤ 0 → |x| = -ₗ x) ∧
    L b |x| = L b x :=
  ⟨abs_nonneg x, le_abs_self x, neg_le_abs x, abs_of_nonneg,
    abs_of_nonpos, by simp [L_eq]⟩

/-! ## Rational scaling
A compact path for literals and multiplications/divisions by them.
We do not aim to normalize arbitrary numerical expressions.
-/

namespace Scale

theorem inv (x : ℝ) (s : Bool) (n d : Nat) (h : Scale x 1 s n d) :
    Scale x⁻¹ 1 s d n := by
  unfold Scale at *
  rw [h]
  cases s <;> simp [sgn]

theorem Kinv (b : Bool) (d : Nat) :
    K b 1 d = -ₗ (K b d 1) := by simp [K, L_eq, RealTerm.neg, neg_div]

theorem Kpower (b : Bool) (n k u : Nat) (e : n.beq (u ^ k) = true) :
    K b n 1 = k ⋆ₗ K b u 1 := by
  rw [Nat.eq_of_beq_eq_true e, K, Nat.cast_one, div_one, Kpow]

end Scale

theorem exp_false (x : ℝ) : 0 < Real.exp x ∧ L false (Real.exp x) = x := by simp [L_eq, den, Real.exp_pos]

theorem pow_rules (b : Bool) (x : ℝ) (n : ℕ) :
    (0 ≤ x → 0 ≤ x ^ n) ∧ (0 < x → 0 < x ^ n) ∧
    L b (x ^ n) = (n : ℝ) * L b x ∧
    ((n : ℝ) ≤ 0 → x ^ n = 1) ∧
    (0 ≤ x → x ≤ 0 → 0 < (n : ℝ) → x ^ n = 0) := by
  refine ⟨fun h => pow_nonneg h _, fun h => pow_pos h _, ?_, ?_, ?_⟩
  · rw [L_eq, L_eq, Real.log_pow, mul_div_assoc]
  · simp +contextual
  · intro h k l
    rw [le_antisymm k h, zero_pow (Nat.cast_pos.mp l).ne']

section Natural
variable (m n : ℕ)

theorem nat_floor (x : ℝ) :
    (⌊x⌋₊ : ℝ) ≤ max x 0 ∧ x < (⌊x⌋₊ : ℝ) +ₗ 1 := by
  refine ⟨?_, Nat.lt_floor_add_one x⟩
  rcases le_total x 0 with h|h
  · simp [Nat.floor_of_nonpos h]
  · rw [max_eq_left h]; exact Nat.floor_le h

end Natural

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
-- module Solutions.OAIQ844VE.Vojta_Geometry_JetCounting_UniformConcentration
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
A slightly stronger version of `LongJets`, allowing the final common image
to have coefficients limited to expressions in **fewer generators** if
the cost-space dimensions compare uniformly (even allowing a bounded dilation
of cost). This will also imply the original.
-/

section
noncomputable section
namespace OAI.NumberTheory.Vojta.Geometry.Jacobian.Count

open Module

def AtScale' (I : Type) [Fintype I] (m p : ℕ) (D : ℝ) (L : ℕ) (H δ : ℝ) : Prop :=
  ∀ (k : Type) [Field k] {R : Type} [CommRing R] [Nontrivial R] [Algebra k R]
    (S : Finset R) (_ : S.card ≤ L)
    (S' : Finset R) (_ : S' ⊆ S)
    (_ : ∃ c ≤ L + 1, ∀ d : ℕ, finrank k (cost k S d) ≤
      (L + 1) * finrank k (cost k S' (c * d : ℕ)))
    {A : Type} [Fintype A] (_ : Fintype.card A ≤ L)
    (path : A → List (Module.End R (MvPolynomial (I × Fin m) R)))
    (_ : ∀ a, (path a).length ≤ L)
    (_ : ∀ a t, t ∈ path a → Move k S p D H t),
    ∃ f : MvPolynomial (I × Fin m) R, f ≠ 0 ∧ Typical k S' p D δ f ∧
      ∀ a, ∃ g, Typical k S p D δ g ∧ (path a).prod g = f

end OAI.NumberTheory.Vojta.Geometry.Jacobian.Count
end
end
end

section
-- module Solutions.OAIQ844VE.Vojta_Geometry_JetCounting_DimensionEstimate
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! From concentration to simultaneous small images. -/

noncomputable section
namespace OAI.NumberTheory.Vojta.Geometry.Jacobian.Count

open MvPolynomial Module Real

variable {I : Type} [Fintype I] {m p : ℕ} {D E δ τ H : ℝ} {g : Finset (Exps I m)}
variable {k : Type} [Field k] {R : Type} [CommRing R] [Algebra k R] {S : Finset R}

lemma dev_le_err {e : Exps I m} (he : shiftEn p e ≤ E) :
    dev p D e ≤ err p D E e :=
  le_add_of_nonneg_right (sub_nonneg.mpr he)

lemma err_nonneg {e : Exps I m} (he : shiftEn p e ≤ E) : 0 ≤ err p D E e := by
  refine le_trans ?_ (dev_le_err he)
  unfold dev
  exact Finset.sum_nonneg fun _ _ => abs_nonneg _

-- Enlarge the coefficient box at each output coordinate to hold the
-- one-step image of typical inputs.
def bump (p : ℕ) (D E H τ : ℝ) (e : Exps I m) : ℕ :=
  ⌊H * (τ * D + err p D E e)⌋₊

end OAI.NumberTheory.Vojta.Geometry.Jacobian.Count
end
end

section
-- module Solutions.OAIQ844VE.Vojta_Geometry_JetCounting_ExponentialMoment
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Exponential moment by product geometric masses

Take rate `q` and independent geometrics in all slots, together with
an extra geometric on ℕ playing the role of slack. Give mass
`exp(-q * (energy + slack))` before normalization.

In `tilt_total` we bound the exponential moment of
`(q/2) * (deviation + slack)`, deviation counting one absolute value
per row around `D = (odd harmonic sum)/q`. This choice is natural
from the continuous analogue with exponentials replacing geometrics:
the row mean there is D. Our mgf estimate reduces entirely to geometric
series. We do both signs of each row deviation and use (a) smallness
of q to handle discreteness, (b) bounded sum of inverse squares.
The downstream argument will condition on energy+slack, giving a
*uniform* distribution on some energy simplex.
-/

noncomputable section
namespace OAI.NumberTheory.Vojta.Geometry.Jacobian.Count
open Real

variable {I : Type} [Fintype I] {m : ℕ}

variable {p : ℕ} {q : ℝ}

lemma row_as_val (i : I) (e : Exps I m) : rowWt p i e = rowVal p (tableEquiv e i) := by
  classical
  rw [rowWt, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp),
    Fintype.sum_prod_type, Finset.sum_eq_single i]
  · simp only [ite_eq_left, nsmul_eq_mul]
    rfl
  · intro i' _ hi; simp [hi]
  · simp

lemma tilt_exps {D : ℝ} (hp : 0 < p) (hq : 0 < q)
    (small : q * m^2 * (p : ℝ)^m ≤ 1) (hD : q * D = oddH m) :
    Tilt (fun e : Exps I m => -q * shiftEn p e) (fun e => q/2 * dev p D e)
      ((2 * exp 5)^Fintype.card I) := by
  have h := Tilt.table fun _ : I => tilt_row hp hq small hD
  rw [Finset.prod_const, Finset.card_univ] at h
  apply Tilt.equiv tableEquiv h
  · intro e
    rw [shiftEn, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp),
      Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [rowBase, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [show tableEquiv e i j = e (i, j) from rfl, nsmul_eq_mul, factor]
    ring
  · intro e
    simp only [dev, Finset.mul_sum, row_as_val]

lemma tilt_total {D : ℝ} (hp : 0 < p) (hq : 0 < q)
    (small : q * m^2 * (p : ℝ)^m ≤ 1) (hD : q * D = oddH m) :
    Tilt (fun x : Exps I m × ℕ => -q * total p x)
      (fun x => q/2 * err p D (total p x) x.1) (bound I) := by
  have h := Tilt.pair (tilt_exps (I := I) hp hq small hD) (tilt_slack hq)
  apply Tilt.equiv (Equiv.refl _) h
  · intro x; rw [Equiv.refl_apply, total, Nat.cast_add, cast_natEnergy]; ring
  · intro x; rw [Equiv.refl_apply, total, Nat.cast_add, cast_natEnergy, err]; ring

end OAI.NumberTheory.Vojta.Geometry.Jacobian.Count
end
end

section
-- module Solutions.OAIQ844VE.Vojta_Geometry_JetCounting_SimplexConcentration
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Concentration on a weighted simplex

Condition the moment bound on fixed energy plus slack. Some fiber has
uniformly bounded average exp((q/2) err). Since q D → ∞ (harmonic
series), this gives arbitrarily tight concentration even with any
fixed exponential penalty on err/D.
-/

noncomputable section
namespace OAI.NumberTheory.Vojta.Geometry.Jacobian.Count
open Real

variable {I : Type} [Fintype I] {m p : ℕ} {D q : ℝ}

lemma moment_grid (I : Type) [Fintype I] (hp : 0 < p) (hq : 0 < q)
    (small : q * m^2 * (p : ℝ)^m ≤ 1) (hD : q * D = oddH m) :
    ∃ E : ℝ, ∃ g : Finset (Exps I m),
      (∀ e, e ∈ g ↔ shiftEn p e ≤ E) ∧
      0 < ∑ e ∈ g, (bound I + 1 - exp (q/2 * err p D E e)) := by
  obtain ⟨t, inst, h⟩ := condition (total p) (fun t => -q * t) _
    (tilt_total (I := I) hp hq small hD)
  refine ⟨t, Finset.univ.map (proj (p := p) t), ?_, ?_⟩
  · intro e
    rw [Finset.mem_map, ← cast_natEnergy, Nat.cast_le]
    constructor
    · rintro ⟨⟨⟨e, n⟩, h⟩, _, rfl⟩
      exact (Nat.le_add_right _ n).trans h.le
    · rintro h
      obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le h
      exact ⟨⟨(e, n), hn.symm⟩, Finset.mem_univ _, rfl⟩
  · rw [Finset.sum_map]
    apply lt_of_lt_of_eq h
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [x.property]
    rfl

variable {a b c τ θ B : ℝ}

lemma concentrated_of_rate (ha : 0 ≤ a) (hc : 0 < c) (hθ : 0 < θ) (hθ' : θ ≤ 1)
    (hcost : (a+c) * θ * (bound I + 1) ≤ c - a)
    (hp : 0 < p) (hq : 0 < q) (hD : 0 < D)
    (small : q * m^2 * (p : ℝ)^m ≤ 1) (rate : q * D = oddH m)
    (hb : b ≤ θ * oddH m / 2) (hτ : 1 ≤ θ * oddH m / 2 * τ) :
    Concentrated I m p D b τ a c := by
  obtain ⟨E, g, hg, hpos⟩ := moment_grid I hp hq small rate
  refine ⟨E, g, hg, ?_⟩
  have count : ((good g p D E τ).card : ℝ) =
      ∑ e ∈ g, if err p D E e ≤ τ * D then (1 : ℝ) else 0 := by
    rw [good, ← Finset.sum_filter]
    simp
  rw [count, ← sub_pos, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply lt_of_lt_of_le (mul_pos (show 0 < (a+c)*θ by positivity) hpos)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun e he => ?_
  rw [← rate] at hb hτ
  apply charge_err ha hc hθ hθ' hcost hq hD hb hτ
  exact add_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) (sub_nonneg.mpr ((hg e).mp he))

open Filter

end OAI.NumberTheory.Vojta.Geometry.Jacobian.Count
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_WittLengthThreshold
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# An explicit length threshold for the positive-slot argument

We make the parameter choices in the slot-counting argument explicit.
For complexity B (generator and path count/length, move cost,
dimension), choose K ≥ exp(B⁸) and aim at error 1/K.
A length parameter m ≥ exp(K²⁰) suffices.

A logarithmic lower bound on the harmonic sum gives concentration
even after weighting deviations exponentially.
-/

namespace OAI.NumberTheory.EffectiveVojta.Jacobian.Charts

open OAI.NumberTheory.Vojta.Geometry.Jacobian.Count Real

variable {I : Type} [Fintype I] {m p L : ℕ} {B H K : ℝ}

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_2 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15528748) (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_4 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 676) (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_6 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 118600) (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_8 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_9 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1759199644876800) (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_11 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_13 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 27090000) (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_14 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_15 :
    Real → Real :=
  fun (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false B

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_16 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 55968) (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_25 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_26 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_29 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 10) (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_58 :
    Nat → Real :=
  fun (L : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec76064_1669_1_28 L)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_108 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec76064_1669_1_52

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_272 :
    Nat → Real :=
  fun (L : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec76064_1669_1_258 L)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_288 :
    Nat → Real :=
  fun (L : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec76064_1669_1_272 L)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_289 :
    Real → Real :=
  fun (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec76064_1669_1_271 B)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_291 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec76064_1669_1_276

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_296 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@OfNat.ofNat.{0} Real (nat_lit 2) (@instOfNatAtLeastTwo.{0} Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat ec76064_1669_1_50 (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_297 :
    Real → Real :=
  fun (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec76064_1669_1_286 B)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_305 :
    Nat → Real :=
  fun (L : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec76064_1669_1_295 L)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_309 :
    Nat → Real :=
  fun (L : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec76064_1669_1_299 L)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_330 :
    Nat → Real → Real :=
  fun (L : Nat) ↦ ec76064_1669_1_77 (ec76064_1669_1_272 L)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_355 :
    Nat → Real :=
  fun (L : Nat) ↦ ec76064_1669_1_330 L (ec76064_1669_1_28 L)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_364 :
    Nat → Real :=
  fun (L : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec76064_1669_1_355 L)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_380 :
    Nat → Real :=
  fun (L : Nat) ↦ ec76064_1669_1_330 L ec76064_1669_1_109

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_430 :
    Nat → Real :=
  fun (L : Nat) ↦ ec76064_1669_1_330 L (ec76064_1669_1_257 L)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_448 :
    Nat → Real :=
  fun (L : Nat) ↦ ec76064_1669_1_330 L (ec76064_1669_1_283 L)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_499 :
    Nat → Real :=
  fun (L : Nat) ↦ ec76064_1669_1_397 L (ec76064_1669_1_272 L)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_517 :
    Nat → Real :=
  fun (L : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec76064_1669_1_497 L)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_525 :
    Nat → Real :=
  fun (L : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec76064_1669_1_492 L)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_631 :
    Nat → Real :=
  fun (L : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec76064_1669_1_629 L)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_638 :
    Nat → Real :=
  fun (L : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec76064_1669_1_632 L)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_13 :
    Real → Real :=
  fun (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false B

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_42 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_43 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_45 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 10) (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_52 :
    Real → Real :=
  fun (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 512) (ec76064_1803_1_13 B)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_76 :
    Real → Real :=
  fun (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 8) (ec76064_1803_1_13 B)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_90 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec76064_1803_1_42

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_102 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 12800) ec76064_1803_1_43

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_104 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec76064_1803_1_42

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_105 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 512) ec76064_1803_1_45

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_106 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec76064_1803_1_42

omit [Fintype I] in
theorem ec76064_1803_1_124 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I), @Eq.{1} Real (ec76064_1803_1_108 I ec_h0) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec76064_1803_1_108 I ec_h0) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne))) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec76064_1803_1_108 I ec_h0)

omit [Fintype I] in
theorem ec76064_1803_1_145 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I) (n : Nat) (x y : Real), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec76064_1803_1_108 I ec_h0) x) y → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec76064_1803_1_108 I ec_h0) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@Nat.cast.{0} Real Real.instNatCast n) x)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@Nat.cast.{0} Real Real.instNatCast n) y) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.scale (ec76064_1803_1_108 I ec_h0)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_161 :
    (I : Type) → Fintype.{0} I → Real :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec76064_1803_1_108 I ec_h0)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_164 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1173) ec76064_1803_1_95

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_172 :
    (I : Type) → Fintype.{0} I → Real :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 57) (ec76064_1803_1_108 I ec_h0)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_177 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 5) ec76064_1803_1_95

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_180 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 20493) ec76064_1803_1_95

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_183 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec76064_1803_1_95

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_187 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 7) ec76064_1803_1_95

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_188 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec76064_1803_1_95

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_189 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 57) ec76064_1803_1_95

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_190 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec76064_1803_1_95

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_234 :
    Real → Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec76064_1803_1_188

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_235 :
    (I : Type) → Fintype.{0} I → Real → Real :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec76064_1803_1_161 I ec_h0)

omit [Fintype I] in
theorem ec76064_1803_1_241 :
    And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (Real.exp ec76064_1803_1_203)) (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp ec76064_1803_1_203)) ec76064_1803_1_203) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false ec76064_1803_1_203

omit [Fintype I] in
theorem ec76064_1803_1_277 :
    @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp ec76064_1803_1_203)) ec76064_1803_1_203 :=
  ec76064_1803_1_241.2

omit [Fintype I] in
theorem ec76064_1803_1_278 :
    @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (Real.exp ec76064_1803_1_203) :=
  ec76064_1803_1_241.1

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_363 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec76064_1803_1_227

omit [Fintype I] in
theorem ec76064_1803_1_382 :
    ∀ (B : Real), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) B → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) B ec76064_1803_1_79)) (And (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) B ec76064_1803_1_79)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec76064_1803_1_79 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false B))) (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) B → @LE.le.{0} Real Real.instLE B (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) B ec76064_1803_1_79) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)))) :=
  fun (B : Real) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.false B ec76064_1803_1_79 (@Eq.refl.{1} Bool Bool.true)).2

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_499 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec76064_1803_1_363 ec76064_1803_1_42

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_544 :
    (I : Type) → Fintype.{0} I → Real :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec76064_1803_1_417 I ec_h0 ec76064_1803_1_95

omit [Fintype I] in
theorem ec76064_1803_1_547 :
    ∀ (B : Real), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (Real.exp (ec76064_1803_1_525 B))) (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec76064_1803_1_525 B))) (ec76064_1803_1_525 B)) :=
  fun (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec76064_1803_1_525 B)

omit [Fintype I] in
theorem ec76064_1803_1_548 :
    ∀ (B : Real), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec76064_1803_1_525 B))) (ec76064_1803_1_525 B) :=
  fun (B : Real) ↦ (ec76064_1803_1_547 B).2

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_550 :
    Real → Real :=
  fun (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec76064_1803_1_525 B)

omit [Fintype I] in
theorem ec76064_1803_1_551 :
    @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (nat_lit 0) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) ec76064_1803_1_203) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 5) ec76064_1803_1_95)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec76064_1803_1_203 ec76064_1803_1_95 Bool.false (nat_lit 5) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 5))

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_558 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec76064_1803_1_533

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_562 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@ec76064_1803_1_1 (@ec76064_1803_1_44 (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_567 :
    Real → Real :=
  fun (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec76064_1803_1_542 B)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_572 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) ec76064_1803_1_562

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_573 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec76064_1803_1_562

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_575 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec76064_1803_1_562

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_586 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 512) ec76064_1803_1_558

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_617 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec76064_1803_1_595

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_636 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec76064_1803_1_617

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_645 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec76064_1803_1_617

omit [Fintype I] in
theorem ec76064_1803_1_648 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I), And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) ec76064_1803_1_595 → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) ec76064_1803_1_595 (ec76064_1803_1_36 I ec_h0))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) ec76064_1803_1_595 → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) ec76064_1803_1_595 (ec76064_1803_1_36 I ec_h0))) (And (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) ec76064_1803_1_595 (ec76064_1803_1_36 I ec_h0))) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@Nat.cast.{0} Real Real.instNatCast (ec76064_1803_1_36 I ec_h0)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec76064_1803_1_595))) (And (@LE.le.{0} Real Real.instLE (@Nat.cast.{0} Real Real.instNatCast (ec76064_1803_1_36 I ec_h0)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) ec76064_1803_1_595 (ec76064_1803_1_36 I ec_h0)) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne))) (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) ec76064_1803_1_595 → @LE.le.{0} Real Real.instLE ec76064_1803_1_595 (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@Nat.cast.{0} Real Real.instNatCast (ec76064_1803_1_36 I ec_h0)) → @Eq.{1} Real (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) ec76064_1803_1_595 (ec76064_1803_1_36 I ec_h0)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)))))) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.pow_rules Bool.false ec76064_1803_1_595 (ec76064_1803_1_36 I ec_h0)

omit [Fintype I] in
theorem ec76064_1803_1_656 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) ec76064_1803_1_595 → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) ec76064_1803_1_595 (ec76064_1803_1_36 I ec_h0))) (And (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) ec76064_1803_1_595 (ec76064_1803_1_36 I ec_h0))) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@Nat.cast.{0} Real Real.instNatCast (ec76064_1803_1_36 I ec_h0)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec76064_1803_1_595))) (And (@LE.le.{0} Real Real.instLE (@Nat.cast.{0} Real Real.instNatCast (ec76064_1803_1_36 I ec_h0)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) ec76064_1803_1_595 (ec76064_1803_1_36 I ec_h0)) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne))) (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) ec76064_1803_1_595 → @LE.le.{0} Real Real.instLE ec76064_1803_1_595 (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@Nat.cast.{0} Real Real.instNatCast (ec76064_1803_1_36 I ec_h0)) → @Eq.{1} Real (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) ec76064_1803_1_595 (ec76064_1803_1_36 I ec_h0)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))))) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ (ec76064_1803_1_648 I ec_h0).2

omit [Fintype I] in
theorem ec76064_1803_1_660 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I), And (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) ec76064_1803_1_595 (ec76064_1803_1_36 I ec_h0))) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@Nat.cast.{0} Real Real.instNatCast (ec76064_1803_1_36 I ec_h0)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec76064_1803_1_595))) (And (@LE.le.{0} Real Real.instLE (@Nat.cast.{0} Real Real.instNatCast (ec76064_1803_1_36 I ec_h0)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) ec76064_1803_1_595 (ec76064_1803_1_36 I ec_h0)) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne))) (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) ec76064_1803_1_595 → @LE.le.{0} Real Real.instLE ec76064_1803_1_595 (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@Nat.cast.{0} Real Real.instNatCast (ec76064_1803_1_36 I ec_h0)) → @Eq.{1} Real (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) ec76064_1803_1_595 (ec76064_1803_1_36 I ec_h0)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)))) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ (ec76064_1803_1_656 I ec_h0).2

omit [Fintype I] in
theorem ec76064_1803_1_667 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) ec76064_1803_1_595 (ec76064_1803_1_36 I ec_h0))) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@Nat.cast.{0} Real Real.instNatCast (ec76064_1803_1_36 I ec_h0)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec76064_1803_1_595)) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ (ec76064_1803_1_660 I ec_h0).1

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_686 :
    Real :=
  ec76064_1803_1_234 ec76064_1803_1_572

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_721 :
    (I : Type) → Fintype.{0} I → Real :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec76064_1803_1_235 I ec_h0 ec76064_1803_1_636

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_730 :
    (I : Type) → Fintype.{0} I → Real :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec76064_1803_1_417 I ec_h0 ec76064_1803_1_617

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_734 :
    (I : Type) → Fintype.{0} I → Real :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (ec76064_1803_1_730 I ec_h0)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_735 :
    (I : Type) → Fintype.{0} I → Real :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec76064_1803_1_732 I ec_h0)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_736 :
    (I : Type) → Fintype.{0} I → Real :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec76064_1803_1_730 I ec_h0)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_746 :
    (I : Type) → Fintype.{0} I → Real :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (ec76064_1803_1_735 I ec_h0)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_772 :
    (I : Type) → Fintype.{0} I → Real :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec76064_1803_1_735 I ec_h0) ec76064_1803_1_42

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_852 :
    (I : Type) → Fintype.{0} I → Real :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec76064_1803_1_813 I ec_h0)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_1273 :
    (I : Type) → Fintype.{0} I → Real :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec76064_1803_1_772 I ec_h0

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_1275 :
    (I : Type) → Fintype.{0} I → Real :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec76064_1803_1_730 I ec_h0

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_1284 :
    (I : Type) → Fintype.{0} I → Real :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec76064_1803_1_852 I ec_h0

omit [Fintype I] in
theorem ec76064_1803_1_1285 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I), @Eq.{1} Real (ec76064_1803_1_108 I ec_h0) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec76064_1803_1_108 I ec_h0) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne))) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec76064_1803_1_124 I ec_h0

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_1294 :
    (I : Type) → Fintype.{0} I → Real :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec76064_1803_1_735 I ec_h0

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_1296 :
    (I : Type) → Fintype.{0} I → Real :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec76064_1803_1_161 I ec_h0

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_1299 :
    (I : Type) → Fintype.{0} I → Real :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec76064_1803_1_734 I ec_h0

omit [Fintype I] in
theorem ec76064_1803_1_1300 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I) (n : Nat) (x y : Real), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec76064_1803_1_108 I ec_h0) x) y → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec76064_1803_1_108 I ec_h0) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@Nat.cast.{0} Real Real.instNatCast n) x)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@Nat.cast.{0} Real Real.instNatCast n) y) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec76064_1803_1_145 I ec_h0

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_1301 :
    (I : Type) → Fintype.{0} I → Real :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec76064_1803_1_544 I ec_h0

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_1311 :
    (I : Type) → Fintype.{0} I → Real :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec76064_1803_1_108 I ec_h0

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_1352 :
    (I : Type) → Fintype.{0} I → Real :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec76064_1803_1_746 I ec_h0

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_1354 :
    (I : Type) → Fintype.{0} I → Real :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec76064_1803_1_721 I ec_h0

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_1359 :
    (I : Type) → Fintype.{0} I → Real :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec76064_1803_1_172 I ec_h0

omit [Fintype I] in
theorem ec76064_1803_1_1370 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) ec76064_1803_1_595 (ec76064_1803_1_36 I ec_h0))) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@Nat.cast.{0} Real Real.instNatCast (ec76064_1803_1_36 I ec_h0)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec76064_1803_1_595)) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec76064_1803_1_667 I ec_h0

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_1374 :
    (I : Type) → Fintype.{0} I → Real :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec76064_1803_1_736 I ec_h0

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_1392 :
    (I : Type) → Fintype.{0} I → Real :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec76064_1803_1_813 I ec_h0

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_5 :
    Real → Real :=
  fun (b : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true b

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_15 :
    Real → Real :=
  fun (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true K

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_43 :
    Real → Real :=
  fun (M : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true M

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_78 :
    Real → Real :=
  fun (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true R

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_88 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 5) (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_89 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 1) (nat_lit 2)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_91 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 2) (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_95 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 10) (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_251 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true ec76064_2162_1_150

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_540 :
    Real → Real :=
  fun (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec76064_2162_1_491 R)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_546 :
    Real → Real :=
  fun (M : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec76064_2162_1_490 M)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_596 :
    Real :=
  @ec76064_2162_1_3 (@ec76064_2162_1_41 Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_612 :
    Real → Real :=
  fun (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec76064_2162_1_580 K)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_613 :
    Real → Real :=
  fun (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec76064_2162_1_579 K)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_634 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true ec76064_2162_1_596

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_640 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true ec76064_2162_1_585

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_648 :
    Real :=
  ec76064_2162_1_26 ec76064_2162_1_596

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_660 :
    Real → Real :=
  fun (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec76064_2162_1_631 K)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_671 :
    Real → Real :=
  fun (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec76064_2162_1_629 K)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_819 :
    Real :=
  ec76064_2162_1_446 ec76064_2162_1_648

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_827 :
    Real → Real :=
  fun (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec76064_2162_1_803 K)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_830 :
    Real → Real :=
  fun (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec76064_2162_1_800 K)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_834 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true ec76064_2162_1_819

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_916 :
    Real → Real → Real :=
  fun (K b : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec76064_2162_1_899 K b)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_964 :
    Real → Real → Real :=
  fun (K b : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec76064_2162_1_932 K b)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1256 :
    Real → Real → Real :=
  fun (K b : Real) ↦ ec76064_2162_1_171 ec76064_2162_1_596 (ec76064_2162_1_932 K b)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1269 :
    Real → Real → Real :=
  fun (K b : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec76064_2162_1_1256 K b)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1276 :
    Real → Real → Real → Real :=
  fun (K b R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec76064_2162_1_1255 K b R)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1312 :
    Real → Real → Real → Real :=
  fun (K b R : Real) ↦ ec76064_2162_1_237 R (ec76064_2162_1_1256 K b)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1322 :
    Real → Real → Real → Real :=
  fun (K b R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec76064_2162_1_1312 K b R)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1379 :
    Real → Real → Real → Real → Real :=
  fun (K b R M : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec76064_2162_1_1370 K b R M)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1437 :
    Real → Real → Real → Real :=
  fun (K b R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec76064_2162_1_1430 K b R)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1465 :
    Real → Real → Real → Real → Real :=
  fun (K b R M : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec76064_2162_1_1458 K b R M)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1511 :
    Real → Real → Real → Real → Real :=
  fun (K b R M : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec76064_2162_1_1501 K b R M)

omit [Fintype I] in
theorem ec76064_3062_1_29 :
    ∀ (m : Nat), @Eq.{1} Real (OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.oddH m) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.oddH m) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne))) :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.oddH m)

omit [Fintype I] in
theorem ec76064_3062_1_36 :
    @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (nat_lit 2)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 2) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kinv Bool.true (nat_lit 2)

omit [Fintype I] in
theorem ec76064_3062_1_37 :
    ∀ (K : Real) (n : Nat), @Eq.{1} Bool (Nat.ble (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) K → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) K n)) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) K → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) K n)) (And (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) K n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true K))) (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) K → @LE.le.{0} Real Real.instLE K (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) K n) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))))) :=
  fun (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.true K

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_40 :
    Real → Real :=
  fun (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true K

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_69 :
    Nat → Real :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.oddH m)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_74 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 10) (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_75 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 5) (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_78 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 1) (nat_lit 2)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_81 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 2) (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_86 :
    Nat → Real → Real :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec76064_3062_1_69 m)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_100 :
    Real → Real :=
  fun (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 8) (ec76064_3062_1_40 K)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_107 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec76064_3062_1_81

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_115 :
    Real → Real :=
  fun (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 128) (ec76064_3062_1_40 K)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_117 :
    Real → Real :=
  fun (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 20) (ec76064_3062_1_40 K)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_119 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 128) ec76064_3062_1_75

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_120 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 128) ec76064_3062_1_74

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_134 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec76064_3062_1_81

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_135 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec76064_3062_1_75

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_137 :
    GroupWithZero.{0} Real :=
  @CommGroupWithZero.toGroupWithZero.{0} Real ec76064_3062_1_109

omit [Fintype I] in
theorem ec76064_3062_1_156 :
    ∀ (r₁ r₂ : Int) (x : Real) {l₁ l₂ l : Mathlib.Tactic.FieldSimp.NF.{0} Real}, @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@MulZeroClass.toMul.{0} Real (@MulZeroOneClass.toMulZeroClass.{0} Real (@MonoidWithZero.toMulZeroOneClass.{0} Real (@GroupWithZero.toMonoidWithZero.{0} Real (@CommGroupWithZero.toGroupWithZero.{0} Real ec76064_3062_1_109)))))) (@Mathlib.Tactic.FieldSimp.NF.eval.{0} Real (@CommGroupWithZero.toGroupWithZero.{0} Real ec76064_3062_1_109) l₁) (@Mathlib.Tactic.FieldSimp.NF.eval.{0} Real (@CommGroupWithZero.toGroupWithZero.{0} Real ec76064_3062_1_109) l₂)) (@Mathlib.Tactic.FieldSimp.NF.eval.{0} Real (@CommGroupWithZero.toGroupWithZero.{0} Real ec76064_3062_1_109) l) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@MulZeroClass.toMul.{0} Real (@MulZeroOneClass.toMulZeroClass.{0} Real (@MonoidWithZero.toMulZeroOneClass.{0} Real (@GroupWithZero.toMonoidWithZero.{0} Real (@CommGroupWithZero.toGroupWithZero.{0} Real ec76064_3062_1_109)))))) (@Mathlib.Tactic.FieldSimp.NF.eval.{0} Real (@CommGroupWithZero.toGroupWithZero.{0} Real ec76064_3062_1_109) (@Mathlib.Tactic.FieldSimp.NF.cons.{0} Real (@Prod.mk.{0, 0} Int Real r₁ x) l₁)) (@Mathlib.Tactic.FieldSimp.NF.eval.{0} Real (@CommGroupWithZero.toGroupWithZero.{0} Real ec76064_3062_1_109) (@Mathlib.Tactic.FieldSimp.NF.cons.{0} Real (@Prod.mk.{0, 0} Int Real r₂ x) l₂))) (@Mathlib.Tactic.FieldSimp.NF.eval.{0} Real (@CommGroupWithZero.toGroupWithZero.{0} Real ec76064_3062_1_109) (@Mathlib.Tactic.FieldSimp.NF.cons.{0} Real (@Prod.mk.{0, 0} Int Real (@HAdd.hAdd.{0, 0, 0} Int Int Int (@instHAdd.{0} Int Int.instAdd) r₁ r₂) x) l)) :=
  @Mathlib.Tactic.FieldSimp.NF.mul_eq_eval₂.{0} Real ec76064_3062_1_109

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_166 :
    Real → Prod.{0, 0} Int Real :=
  ec76064_3062_1_43 ec76064_3062_1_106

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_169 :
    Int :=
  ec76064_3062_1_38 ec76064_3062_1_106

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_171 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 297) ec76064_3062_1_123

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_175 :
    CommGroupWithZero.{0} Real :=
  @inferInstance.{1} (CommGroupWithZero.{0} Real) ec76064_3062_1_109

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_176 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 425) ec76064_3062_1_123

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_182 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true ec76064_3062_1_123

omit [Fintype I] in
theorem ec76064_3062_1_204 :
    ∀ (x : Real), @Eq.{1} Real x (@Mathlib.Tactic.FieldSimp.NF.eval.{0} Real ec76064_3062_1_137 (@List.cons.{0} (Prod.{0, 0} Int Real) (@Prod.mk.{0, 0} Int Real (@OfNat.ofNat.{0} Int (nat_lit 1) (@instOfNat (nat_lit 1))) x) (@List.nil.{0} (Prod.{0, 0} Int Real)))) :=
  @Mathlib.Tactic.FieldSimp.NF.atom_eq_eval.{0} Real ec76064_3062_1_137

omit [Fintype I] in
theorem ec76064_3062_1_205 :
    ∀ {l₁ l₂ l : Mathlib.Tactic.FieldSimp.NF.{0} Real} {x₁ x₂ : Real}, @Eq.{1} Real x₁ (@Mathlib.Tactic.FieldSimp.NF.eval.{0} Real ec76064_3062_1_137 l₁) → @Eq.{1} Real x₂ (@Mathlib.Tactic.FieldSimp.NF.eval.{0} Real ec76064_3062_1_137 l₂) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@MulZeroClass.toMul.{0} Real (@MulZeroOneClass.toMulZeroClass.{0} Real (@MonoidWithZero.toMulZeroOneClass.{0} Real (@GroupWithZero.toMonoidWithZero.{0} Real ec76064_3062_1_137))))) (@Mathlib.Tactic.FieldSimp.NF.eval.{0} Real ec76064_3062_1_137 l₁) (@Mathlib.Tactic.FieldSimp.NF.eval.{0} Real ec76064_3062_1_137 l₂)) (@Mathlib.Tactic.FieldSimp.NF.eval.{0} Real ec76064_3062_1_137 l) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@MulZeroClass.toMul.{0} Real (@MulZeroOneClass.toMulZeroClass.{0} Real (@MonoidWithZero.toMulZeroOneClass.{0} Real (@GroupWithZero.toMonoidWithZero.{0} Real ec76064_3062_1_137))))) x₁ x₂) (@Mathlib.Tactic.FieldSimp.NF.eval.{0} Real ec76064_3062_1_137 l) :=
  @Mathlib.Tactic.FieldSimp.NF.mul_eq_eval.{0} Real ec76064_3062_1_137

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_207 :
    MonoidWithZero.{0} Real :=
  @GroupWithZero.toMonoidWithZero.{0} Real ec76064_3062_1_137

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_213 :
    Nat → Real :=
  fun (m : Nat) ↦ ec76064_3062_1_86 m ec76064_3062_1_81

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_214 :
    Mathlib.Tactic.FieldSimp.NF.{0} Real → Real :=
  @Mathlib.Tactic.FieldSimp.NF.eval.{0} Real ec76064_3062_1_137

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_223 :
    GroupWithZero.{0} Real :=
  @CommGroupWithZero.toGroupWithZero.{0} Real ec76064_3062_1_175

omit [Fintype I] in
theorem ec76064_3062_1_224 :
    ∀ (p : Prod.{0, 0} Int Real) (l : Mathlib.Tactic.FieldSimp.NF.{0} Real), @Eq.{1} Real (@Mathlib.Tactic.FieldSimp.NF.eval.{0} Real (@CommGroupWithZero.toGroupWithZero.{0} Real ec76064_3062_1_175) (@Mathlib.Tactic.FieldSimp.NF.cons.{0} Real p l)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@MulZeroClass.toMul.{0} Real (@MulZeroOneClass.toMulZeroClass.{0} Real (@MonoidWithZero.toMulZeroOneClass.{0} Real (@GroupWithZero.toMonoidWithZero.{0} Real (@CommGroupWithZero.toGroupWithZero.{0} Real ec76064_3062_1_175)))))) (@Mathlib.Tactic.FieldSimp.NF.eval.{0} Real (@CommGroupWithZero.toGroupWithZero.{0} Real ec76064_3062_1_175) l) (@Mathlib.Tactic.FieldSimp.zpow'.{0} Real (@CommGroupWithZero.toGroupWithZero.{0} Real ec76064_3062_1_175) (@Prod.snd.{0, 0} Int Real p) (@Prod.fst.{0, 0} Int Real p))) :=
  @Mathlib.Tactic.FieldSimp.NF.eval_cons.{0} Real ec76064_3062_1_175

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_228 :
    Nat → Prod.{0, 0} Int Real :=
  fun (m : Nat) ↦ ec76064_3062_1_166 (OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.oddH m)

omit [Fintype I] in
theorem ec76064_3062_1_241 :
    ∀ (m : Nat) (f : Real → Real), @Eq.{1} Real (ec76064_3062_1_73 m) (ec76064_3062_1_73 m) → @Eq.{1} Real (f (ec76064_3062_1_73 m)) (f (ec76064_3062_1_73 m)) :=
  fun (m : Nat) ↦ @congr_arg.{1, 1} Real Real (ec76064_3062_1_73 m) (ec76064_3062_1_73 m)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_248 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec76064_3062_1_134 ec76064_3062_1_75

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_250 :
    DivInvOneMonoid.{0} Real :=
  @DivisionMonoid.toDivInvOneMonoid.{0} Real (@DivisionCommMonoid.toDivisionMonoid.{0} Real (@CommGroupWithZero.toDivisionCommMonoid.{0} Real ec76064_3062_1_109))

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_258 :
    MulZeroOneClass.{0} Real :=
  @MonoidWithZero.toMulZeroOneClass.{0} Real ec76064_3062_1_207

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_261 :
    Real → Prod.{0, 0} Int Real :=
  ec76064_3062_1_43 ec76064_3062_1_169

omit [Fintype I] in
theorem ec76064_3062_1_268 :
    ∀ (K : Real), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) K → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) K ec76064_3062_1_104)) (And (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) K ec76064_3062_1_104)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec76064_3062_1_104 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true K))) (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) K → @LE.le.{0} Real Real.instLE K (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) K ec76064_3062_1_104) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)))) :=
  fun (K : Real) ↦ (ec76064_3062_1_37 K ec76064_3062_1_104 (@Eq.refl.{1} Bool Bool.true)).2

omit [Fintype I] in
theorem ec76064_3062_1_269 :
    ∀ (K : Real), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) K → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) K ec76064_3062_1_94)) (And (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) K ec76064_3062_1_94)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec76064_3062_1_94 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true K))) (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) K → @LE.le.{0} Real Real.instLE K (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) K ec76064_3062_1_94) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)))) :=
  fun (K : Real) ↦ (ec76064_3062_1_37 K ec76064_3062_1_94 (@Eq.refl.{1} Bool Bool.true)).2

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_272 :
    Nat → Prod.{0, 0} Int Real :=
  fun (m : Nat) ↦ ec76064_3062_1_43 ec76064_3062_1_93 (ec76064_3062_1_73 m)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_273 :
    Nat → Prod.{0, 0} Int Real :=
  fun (m : Nat) ↦ ec76064_3062_1_43 ec76064_3062_1_103 (ec76064_3062_1_73 m)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_276 :
    Mathlib.Tactic.FieldSimp.NF.{0} Real → Real :=
  @Mathlib.Tactic.FieldSimp.NF.eval.{0} Real ec76064_3062_1_223

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_277 :
    Nat → Prod.{0, 0} Int Real :=
  fun (m : Nat) ↦ ec76064_3062_1_166 (ec76064_3062_1_73 m)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_281 :
    Real → Int → Real :=
  @Mathlib.Tactic.FieldSimp.zpow'.{0} Real ec76064_3062_1_223

omit [Fintype I] in
theorem ec76064_3062_1_282 :
    ∀ (e : Real) {t t_n t_d : Mathlib.Tactic.FieldSimp.NF.{0} Real}, @Eq.{1} Real (@Mathlib.Tactic.FieldSimp.NF.eval.{0} Real (@CommGroupWithZero.toGroupWithZero.{0} Real ec76064_3062_1_109) t) (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real (@GroupWithZero.toDivInvMonoid.{0} Real (@CommGroupWithZero.toGroupWithZero.{0} Real ec76064_3062_1_109)))) (@Mathlib.Tactic.FieldSimp.NF.eval.{0} Real (@CommGroupWithZero.toGroupWithZero.{0} Real ec76064_3062_1_109) t_n) (@Mathlib.Tactic.FieldSimp.NF.eval.{0} Real (@CommGroupWithZero.toGroupWithZero.{0} Real ec76064_3062_1_109) t_d)) → @Eq.{1} Real (@Mathlib.Tactic.FieldSimp.NF.eval.{0} Real (@CommGroupWithZero.toGroupWithZero.{0} Real ec76064_3062_1_109) (@Mathlib.Tactic.FieldSimp.NF.cons.{0} Real (@Prod.mk.{0, 0} Int Real ec76064_3062_1_106 e) t)) (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real (@GroupWithZero.toDivInvMonoid.{0} Real (@CommGroupWithZero.toGroupWithZero.{0} Real ec76064_3062_1_109)))) (@Mathlib.Tactic.FieldSimp.NF.eval.{0} Real (@CommGroupWithZero.toGroupWithZero.{0} Real ec76064_3062_1_109) (@Mathlib.Tactic.FieldSimp.NF.cons.{0} Real (@Prod.mk.{0, 0} Int Real ec76064_3062_1_106 e) t_n)) (@Mathlib.Tactic.FieldSimp.NF.eval.{0} Real (@CommGroupWithZero.toGroupWithZero.{0} Real ec76064_3062_1_109) t_d)) :=
  @Mathlib.Tactic.FieldSimp.NF.cons_eq_div_of_eq_div.{0} Real ec76064_3062_1_109 ec76064_3062_1_106

omit [Fintype I] in
theorem ec76064_3062_1_287 :
    @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 10) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 2) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 5) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.true (nat_lit 10) (nat_lit 1) (nat_lit 2) (nat_lit 5) (@Eq.refl.{1} Bool Bool.true) (@Eq.refl.{1} Bool Bool.true)

omit [Fintype I] in
theorem ec76064_3062_1_290 :
    ∀ (K : Real), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) K ec76064_3062_1_104)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec76064_3062_1_104 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true K)) :=
  fun (K : Real) ↦ (ec76064_3062_1_268 K).2.1

omit [Fintype I] in
theorem ec76064_3062_1_291 :
    ∀ (K : Real), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) K ec76064_3062_1_94)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec76064_3062_1_94 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true K)) :=
  fun (K : Real) ↦ (ec76064_3062_1_269 K).2.1

omit [Fintype I] in
theorem ec76064_3062_1_295 :
    ∀ {l l_n n : Real}, @Eq.{1} Real l (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real (@DivInvOneMonoid.toDivInvMonoid.{0} Real ec76064_3062_1_250))) l_n (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real (@InvOneClass.toOne.{0} Real (@DivInvOneMonoid.toInvOneClass.{0} Real ec76064_3062_1_250))))) → @Eq.{1} Real l_n n → @Eq.{1} Real l n :=
  @Mathlib.Tactic.FieldSimp.eq_div_of_eq_one_of_subst.{0} Real ec76064_3062_1_250

omit [Fintype I] in
theorem ec76064_3062_1_300 :
    ∀ (a : Real), @Eq.{1} Real (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real (@DivInvOneMonoid.toDivInvMonoid.{0} Real ec76064_3062_1_250))) a (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real (@InvOneClass.toOne.{0} Real (@DivInvOneMonoid.toInvOneClass.{0} Real ec76064_3062_1_250))))) a :=
  @div_one.{0} Real ec76064_3062_1_250

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_307 :
    MulOneClass.{0} Real :=
  @MulZeroOneClass.toMulOneClass.{0} Real ec76064_3062_1_258

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_313 :
    Real :=
  ec76064_3062_1_214 ec76064_3062_1_71

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_314 :
    MulZeroClass.{0} Real :=
  @MulZeroOneClass.toMulZeroClass.{0} Real ec76064_3062_1_258

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_319 :
    MulZeroOneClass.{0} Real :=
  @MonoidWithZero.toMulZeroOneClass.{0} Real (@GroupWithZero.toMonoidWithZero.{0} Real ec76064_3062_1_223)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_323 :
    Zero.{0} Real :=
  @MulZeroClass.toZero.{0} Real ec76064_3062_1_314

omit [Fintype I] in
theorem ec76064_3062_1_329 :
    ∀ (a : Real), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@MulOne.toMul.{0} Real (@MulOneClass.toMulOne.{0} Real ec76064_3062_1_307))) a (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real (@MulOne.toOne.{0} Real (@MulOneClass.toMulOne.{0} Real ec76064_3062_1_307))))) a :=
  @mul_one.{0} Real ec76064_3062_1_307

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_330 :
    Nat → Real :=
  fun (m : Nat) ↦ ec76064_3062_1_203 m ec76064_3062_1_123

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_331 :
    Mul.{0} Real :=
  @MulZeroClass.toMul.{0} Real ec76064_3062_1_314

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_336 :
    One.{0} Real :=
  @InvOneClass.toOne.{0} Real (@DivInvOneMonoid.toInvOneClass.{0} Real ec76064_3062_1_250)

omit [Fintype I] in
theorem ec76064_3062_1_337 :
    ∀ (a : Real), @Eq.{1} Real (@Mathlib.Tactic.FieldSimp.zpow'.{0} Real (@ec76064_3062_1_52 ec76064_3062_1_223) a (@OfNat.ofNat.{0} Int (nat_lit 1) (@instOfNat (nat_lit 1)))) a :=
  @Mathlib.Tactic.FieldSimp.zpow'_one.{0} Real (@ec76064_3062_1_52 ec76064_3062_1_223)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_340 :
    Nat → Mathlib.Tactic.FieldSimp.NF.{0} Real :=
  fun (m : Nat) ↦ @Mathlib.Tactic.FieldSimp.NF.cons.{0} Real (ec76064_3062_1_228 m) ec76064_3062_1_71

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_343 :
    MulZeroClass.{0} Real :=
  @MulZeroOneClass.toMulZeroClass.{0} Real (@MonoidWithZero.toMulZeroOneClass.{0} Real (@GroupWithZero.toMonoidWithZero.{0} Real (@ec76064_3062_1_52 ec76064_3062_1_137)))

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_344 :
    Nat → Mathlib.Tactic.FieldSimp.NF.{0} Real → Mathlib.Tactic.FieldSimp.NF.{0} Real :=
  fun (m : Nat) ↦ @Mathlib.Tactic.FieldSimp.NF.cons.{0} Real (ec76064_3062_1_261 (ec76064_3062_1_73 m))

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_351 :
    Real → Real → Real :=
  @ec76064_3062_1_65 (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real (@GroupWithZero.toDivInvMonoid.{0} Real ec76064_3062_1_137)))

omit [Fintype I] in
theorem ec76064_3062_1_356 :
    ∀ (m : Nat) (a₂ : Prod.{0, 0} Int Real) {l₁ l₂ l : Mathlib.Tactic.FieldSimp.NF.{0} Real}, @Eq.{1} Real (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real (@GroupWithZero.toDivInvMonoid.{0} Real (@CommGroupWithZero.toGroupWithZero.{0} Real ec76064_3062_1_109)))) (@Mathlib.Tactic.FieldSimp.NF.eval.{0} Real (@CommGroupWithZero.toGroupWithZero.{0} Real ec76064_3062_1_109) (@Mathlib.Tactic.FieldSimp.NF.cons.{0} Real (ec76064_3062_1_228 m) l₁)) (@Mathlib.Tactic.FieldSimp.NF.eval.{0} Real (@CommGroupWithZero.toGroupWithZero.{0} Real ec76064_3062_1_109) l₂)) (@Mathlib.Tactic.FieldSimp.NF.eval.{0} Real (@CommGroupWithZero.toGroupWithZero.{0} Real ec76064_3062_1_109) l) → @Eq.{1} Real (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real (@GroupWithZero.toDivInvMonoid.{0} Real (@CommGroupWithZero.toGroupWithZero.{0} Real ec76064_3062_1_109)))) (@Mathlib.Tactic.FieldSimp.NF.eval.{0} Real (@CommGroupWithZero.toGroupWithZero.{0} Real ec76064_3062_1_109) (@Mathlib.Tactic.FieldSimp.NF.cons.{0} Real (ec76064_3062_1_228 m) l₁)) (@Mathlib.Tactic.FieldSimp.NF.eval.{0} Real (@CommGroupWithZero.toGroupWithZero.{0} Real ec76064_3062_1_109) (@Mathlib.Tactic.FieldSimp.NF.cons.{0} Real a₂ l₂))) (@Mathlib.Tactic.FieldSimp.NF.eval.{0} Real (@CommGroupWithZero.toGroupWithZero.{0} Real ec76064_3062_1_109) (@Mathlib.Tactic.FieldSimp.NF.cons.{0} Real (@Prod.mk.{0, 0} Int Real (@Neg.neg.{0} Int Int.instNegInt (@Prod.fst.{0, 0} Int Real a₂)) (@Prod.snd.{0, 0} Int Real a₂)) l)) :=
  fun (m : Nat) ↦ @Mathlib.Tactic.FieldSimp.NF.div_eq_eval₃.{0} Real ec76064_3062_1_109 (ec76064_3062_1_228 m)

omit [Fintype I] in
theorem ec76064_3062_1_358 :
    ∀ {a b c D e f : Real}, @Eq.{1} Real a b → @Eq.{1} Real b c → @Eq.{1} Real c (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real ec76064_3062_1_331) D e) → @Eq.{1} Real e f → @Eq.{1} Real a (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real ec76064_3062_1_331) D f) :=
  @Mathlib.Tactic.FieldSimp.eq_mul_of_eq_eq_eq_mul.{0} Real ec76064_3062_1_331

omit [Fintype I] in
theorem ec76064_3062_1_361 :
    ∀ (a : Real), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@MulOne.toMul.{0} Real (@MulOneClass.toMulOne.{0} Real (@MulZeroOneClass.toMulOneClass.{0} Real ec76064_3062_1_319)))) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real (@MulOne.toOne.{0} Real (@MulOneClass.toMulOne.{0} Real (@MulZeroOneClass.toMulOneClass.{0} Real ec76064_3062_1_319))))) a) a :=
  @one_mul.{0} Real (@MulZeroOneClass.toMulOneClass.{0} Real ec76064_3062_1_319)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_362 :
    Nat → Mathlib.Tactic.FieldSimp.NF.{0} Real :=
  fun (m : Nat) ↦ @Mathlib.Tactic.FieldSimp.NF.cons.{0} Real (ec76064_3062_1_273 m) ec76064_3062_1_71

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_365 :
    Nat → Mathlib.Tactic.FieldSimp.NF.{0} Real :=
  fun (m : Nat) ↦ @Mathlib.Tactic.FieldSimp.NF.cons.{0} Real (ec76064_3062_1_277 m) ec76064_3062_1_71

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_374 :
    Real → Real :=
  fun (K : Real) ↦ Real.exp (ec76064_3062_1_364 K)

omit [Fintype I] in
theorem ec76064_3062_1_375 :
    ∀ (m p : Nat), @Eq.{1} Real (ec76064_3062_1_347 m p) (ec76064_3062_1_347 m p) :=
  fun (m p : Nat) ↦ @rfl.{1} Real (ec76064_3062_1_347 m p)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_378 :
    Real :=
  @ec76064_3062_1_34 (@One.toOfNat1.{0} Real ec76064_3062_1_336)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_379 :
    Real → Real :=
  fun (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec76064_3062_1_364 K)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_381 :
    Real → Real :=
  fun (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec76064_3062_1_360 K)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_383 :
    Real → Real :=
  fun (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec76064_3062_1_363 K)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_389 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true ec76064_3062_1_376

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_392 :
    Nat → Mathlib.Tactic.FieldSimp.NF.{0} Real :=
  fun (m : Nat) ↦ ec76064_3062_1_344 m ec76064_3062_1_71

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_393 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true ec76064_3062_1_373

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_395 :
    Real → Real → Real :=
  @ec76064_3062_1_68 (@instHMul.{0} Real ec76064_3062_1_331)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_398 :
    Nat → Real :=
  fun (m : Nat) ↦ ec76064_3062_1_342 m ec76064_3062_1_102

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_399 :
    Real → Real :=
  fun (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec76064_3062_1_381 K)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_401 :
    Real → Nat → Real :=
  @ec76064_3062_1_72 (@ec76064_3062_1_50 (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@MonoidWithZero.toMonoid.{0} Real ec76064_3062_1_207))))

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_404 :
    Real → Real :=
  fun (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec76064_3062_1_397 K)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_406 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 128) ec76064_3062_1_389

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_411 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec76064_3062_1_393

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_416 :
    Nat → Nat → Prod.{0, 0} Int Real :=
  fun (m p : Nat) ↦ ec76064_3062_1_166 (ec76064_3062_1_347 m p)

omit [Fintype I] in
theorem ec76064_3062_1_418 :
    ∀ {x x' y y' : Real}, @Eq.{1} Real x x' → @Eq.{1} Real y y' → @Eq.{1} Real (ec76064_3062_1_395 x y) (ec76064_3062_1_395 x' y') :=
  @ec76064_3062_1_66 ec76064_3062_1_395

omit [Fintype I] in
theorem ec76064_3062_1_422 :
    ∀ (m : Nat) {r : Nat}, @Ne.{1} Nat r (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) → ∀ {x : Real}, @Eq.{1} Real x (@Mathlib.Tactic.FieldSimp.NF.eval.{0} Real (@CommGroupWithZero.toGroupWithZero.{0} Real ec76064_3062_1_109) (ec76064_3062_1_365 m)) → @Eq.{1} Real (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@MonoidWithZero.toMonoid.{0} Real (@GroupWithZero.toMonoidWithZero.{0} Real (@CommGroupWithZero.toGroupWithZero.{0} Real ec76064_3062_1_109)))))) x r) (@Mathlib.Tactic.FieldSimp.NF.eval.{0} Real (@CommGroupWithZero.toGroupWithZero.{0} Real ec76064_3062_1_109) (@HPow.hPow.{0, 0, 0} (Mathlib.Tactic.FieldSimp.NF.{0} Real) Nat (Mathlib.Tactic.FieldSimp.NF.{0} Real) (@instHPow.{0, 0} (Mathlib.Tactic.FieldSimp.NF.{0} Real) Nat (@Mathlib.Tactic.FieldSimp.NF.instPowNat.{0} Real)) (ec76064_3062_1_365 m) r)) :=
  fun (m : Nat) ↦ @Mathlib.Tactic.FieldSimp.NF.pow_eq_eval.{0} Real ec76064_3062_1_109 (ec76064_3062_1_365 m)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_426 :
    Nat → Real :=
  fun (m : Nat) ↦ ec76064_3062_1_214 (ec76064_3062_1_340 m)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_427 :
    Nat → Nat → Real :=
  fun (m : Nat) ↦ ec76064_3062_1_401 (ec76064_3062_1_73 m)

omit [Fintype I] in
theorem ec76064_3062_1_429 :
    @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true ec76064_3062_1_376) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 10) (nat_lit 1)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.liftUnit Bool.true ec76064_3062_1_376 Bool.false (nat_lit 10) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_431 :
    Nat → Nat → Mathlib.Tactic.FieldSimp.NF.{0} Real → Mathlib.Tactic.FieldSimp.NF.{0} Real :=
  fun (m p : Nat) ↦ @Mathlib.Tactic.FieldSimp.NF.cons.{0} Real (ec76064_3062_1_416 m p)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_434 :
    Nat → Real :=
  fun (m : Nat) ↦ ec76064_3062_1_214 (ec76064_3062_1_365 m)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_441 :
    Nat → Real :=
  fun (m : Nat) ↦ ec76064_3062_1_276 (ec76064_3062_1_340 m)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_445 :
    Nat → Nat → Prod.{0, 0} Int Real :=
  fun (m p : Nat) ↦ ec76064_3062_1_261 (ec76064_3062_1_347 m p)

omit [Fintype I] in
theorem ec76064_3062_1_448 :
    @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@MulOne.toMul.{0} Real (@MulOneClass.toMulOne.{0} Real ec76064_3062_1_307))) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real (@MulOne.toOne.{0} Real (@MulOneClass.toMulOne.{0} Real ec76064_3062_1_307)))) ec76064_3062_1_313) ec76064_3062_1_313 :=
  @one_mul.{0} Real ec76064_3062_1_307 ec76064_3062_1_313

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_449 :
    Nat → Real → Real :=
  fun (m : Nat) (K : Real) ↦ ec76064_3062_1_86 m (ec76064_3062_1_404 K)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_453 :
    Nat → Real :=
  fun (m : Nat) ↦ ec76064_3062_1_276 (ec76064_3062_1_365 m)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_455 :
    Nat → Real :=
  fun (m : Nat) ↦ ec76064_3062_1_214 (ec76064_3062_1_392 m)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_456 :
    Nat → Real :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec76064_3062_1_444 m)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_459 :
    Nat → Nat → Mathlib.Tactic.FieldSimp.NF.{0} Real → Mathlib.Tactic.FieldSimp.NF.{0} Real :=
  fun (m p : Nat) ↦ @Mathlib.Tactic.FieldSimp.NF.cons.{0} Real (ec76064_3062_1_445 m p)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_464 :
    Nat → Real :=
  fun (m : Nat) ↦ ec76064_3062_1_427 m ec76064_3062_1_102

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_465 :
    Nat → Nat → Mathlib.Tactic.FieldSimp.NF.{0} Real :=
  fun (m p : Nat) ↦ ec76064_3062_1_431 m p ec76064_3062_1_71

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_466 :
    Nat → Real :=
  fun (m : Nat) ↦ ec76064_3062_1_427 m ec76064_3062_1_95

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_470 :
    Nat → Real → Real :=
  fun (m : Nat) (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec76064_3062_1_454 m K)

omit [Fintype I] in
theorem ec76064_3062_1_471 :
    @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (nat_lit 0) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) ec76064_3062_1_393) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 1) ec76064_3062_1_123)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec76064_3062_1_393 ec76064_3062_1_123 Bool.false (nat_lit 1) (nat_lit 0) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.logTwo

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_477 :
    Nat → Mathlib.Tactic.FieldSimp.NF.{0} Real :=
  fun (m : Nat) ↦ ec76064_3062_1_344 m (ec76064_3062_1_340 m)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_479 :
    Nat → Mathlib.Tactic.FieldSimp.NF.{0} Real :=
  fun (m : Nat) ↦ @Mathlib.Tactic.FieldSimp.NF.cons.{0} Real (ec76064_3062_1_43 ec76064_3062_1_178 (ec76064_3062_1_73 m)) (ec76064_3062_1_340 m)

omit [Fintype I] in
theorem ec76064_3062_1_489 :
    ∀ (K y a b c : Real), @Eq.{1} Real (ec76064_3062_1_481 K) a → @Eq.{1} Real y b → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) a b) c → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec76064_3062_1_481 K) y) c :=
  fun (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec76064_3062_1_481 K)

omit [Fintype I] in
theorem ec76064_3062_1_491 :
    ∀ (K : Real), @Eq.{1} Real (ec76064_3062_1_481 K) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec76064_3062_1_481 K) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne))) :=
  fun (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec76064_3062_1_481 K)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_495 :
    Real → Real :=
  fun (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec76064_3062_1_481 K)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_504 :
    Nat → Real :=
  fun (m : Nat) ↦ ec76064_3062_1_281 (ec76064_3062_1_64 (ec76064_3062_1_228 m)) (ec76064_3062_1_16 (ec76064_3062_1_228 m))

omit [Fintype I] in
theorem ec76064_3062_1_506 :
    @PosMulReflectLE.{0} Real ec76064_3062_1_331 ec76064_3062_1_323 (@PartialOrder.toPreorder.{0} Real (@LinearOrder.toPartialOrder.{0} Real Real.linearOrder)) :=
  @PosMulStrictMono.toPosMulReflectLE.{0} Real ec76064_3062_1_331 ec76064_3062_1_323 Real.linearOrder ec76064_3062_1_85

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_514 :
    Real → Real :=
  @ec76064_3062_1_68 (@instHMul.{0} Real (@MulZeroClass.toMul.{0} Real (@MulZeroOneClass.toMulZeroClass.{0} Real ec76064_3062_1_319))) (ec76064_3062_1_276 ec76064_3062_1_71)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_528 :
    Nat → Real :=
  fun (m : Nat) ↦ ec76064_3062_1_281 (ec76064_3062_1_64 (ec76064_3062_1_277 m)) (ec76064_3062_1_16 (ec76064_3062_1_277 m))

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_542 :
    Nat → Real → Real :=
  fun (m : Nat) (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec76064_3062_1_531 m K)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_550 :
    Nat → Nat → Mathlib.Tactic.FieldSimp.NF.{0} Real :=
  fun (m p : Nat) ↦ ec76064_3062_1_431 m p (ec76064_3062_1_362 m)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_568 :
    Real → Real :=
  fun (K : Real) ↦ ec76064_3062_1_519 K ec76064_3062_1_123

omit [Fintype I] in
theorem ec76064_3062_1_570 :
    ∀ (K : Real), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec76064_3062_1_568 K) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne))) (ec76064_3062_1_568 K) :=
  fun (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.right (ec76064_3062_1_568 K)

omit [Fintype I] in
theorem ec76064_3062_1_573 :
    ∀ (K : Real), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) (ec76064_3062_1_568 K)) (ec76064_3062_1_568 K) :=
  fun (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.left (ec76064_3062_1_568 K)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_576 :
    Nat → Real → Real :=
  fun (m : Nat) (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec76064_3062_1_542 m K) ec76064_3062_1_78

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_581 :
    Nat → Real → Real :=
  fun (m : Nat) ↦ ec76064_3062_1_395 (ec76064_3062_1_455 m)

omit [Fintype I] in
theorem ec76064_3062_1_588 :
    ∀ (m : Nat) (K : Real), @LE.le.{0} Real Real.instLE (Real.exp (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) K (@OfNat.ofNat.{0} Nat (nat_lit 20) (instOfNatNat (nat_lit 20))))) (@Nat.cast.{0} Real Real.instNatCast m) → @LT.lt.{0} Real (@Preorder.toLT.{0} Real Real.instPreorder) ec76064_3062_1_131 (ec76064_3062_1_73 m) :=
  fun (m : Nat) (K : Real) (hm : @LE.le.{0} Real Real.instLE (Real.exp (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) K (@OfNat.ofNat.{0} Nat (nat_lit 20) (instOfNatNat (nat_lit 20))))) (@Nat.cast.{0} Real Real.instNatCast m)) ↦ @lt_of_lt_of_le.{0} Real Real.instPreorder ec76064_3062_1_131 (ec76064_3062_1_374 K) (ec76064_3062_1_73 m) (Real.exp_pos (ec76064_3062_1_364 K)) hm

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_619 :
    Nat → Real → Real :=
  fun (m : Nat) (K : Real) ↦ ec76064_3062_1_203 m (ec76064_3062_1_568 K)

omit [Fintype I] in
theorem ec76064_3062_1_625 :
    ∀ (m : Nat), @Eq.{1} Real (ec76064_3062_1_73 m) (ec76064_3062_1_434 m) :=
  fun (m : Nat) ↦ @Eq.trans.{1} Real (ec76064_3062_1_73 m) (ec76064_3062_1_73 m) (ec76064_3062_1_434 m) (@Eq.refl.{1} Real (ec76064_3062_1_73 m)) (ec76064_3062_1_204 (ec76064_3062_1_73 m))

omit [Fintype I] in
theorem ec76064_3062_1_667 :
    @LE.le.{0} Real Real.instLE ec76064_3062_1_123 ec76064_3062_1_393 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe ec76064_3062_1_393 ec76064_3062_1_123 ec76064_3062_1_471

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_670 :
    Nat → Nat → Mathlib.Tactic.FieldSimp.NF.{0} Real :=
  fun (m p : Nat) ↦ @Mathlib.Tactic.FieldSimp.NF.cons.{0} Real (ec76064_3062_1_43 ec76064_3062_1_90 (ec76064_3062_1_347 m p)) (ec76064_3062_1_477 m)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_679 :
    Nat → Nat → Mathlib.Tactic.FieldSimp.NF.{0} Real :=
  fun (m p : Nat) ↦ ec76064_3062_1_459 m p (ec76064_3062_1_477 m)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_681 :
    Nat → Nat → Mathlib.Tactic.FieldSimp.NF.{0} Real :=
  fun (m p : Nat) ↦ ec76064_3062_1_459 m p (ec76064_3062_1_479 m)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_696 :
    Nat → Nat → Real :=
  fun (m p : Nat) ↦ ec76064_3062_1_214 (ec76064_3062_1_670 m p)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_698 :
    Nat → Nat → Real :=
  fun (m p : Nat) ↦ ec76064_3062_1_395 (ec76064_3062_1_466 m) (ec76064_3062_1_347 m p)

omit [Fintype I] in
theorem ec76064_3062_1_706 :
    ∀ (m : Nat) (K : Real), @Eq.{1} Real (ec76064_3062_1_704 m K) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec76064_3062_1_704 m K) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne))) :=
  fun (m : Nat) (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec76064_3062_1_704 m K)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_708 :
    Nat → Real → Real :=
  fun (m : Nat) (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec76064_3062_1_704 m K)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_710 :
    Nat → Real → Real :=
  fun (m : Nat) (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec76064_3062_1_704 m K)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_716 :
    Nat → Real :=
  fun (m : Nat) ↦ ec76064_3062_1_581 m (ec76064_3062_1_426 m)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_723 :
    Nat → Real → Real → Real :=
  fun (m : Nat) (K : Real) ↦ ec76064_3062_1_150 (ec76064_3062_1_704 m K)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_724 :
    Nat → Real :=
  fun (m : Nat) ↦ ec76064_3062_1_581 m (ec76064_3062_1_434 m)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_725 :
    Nat → Real :=
  fun (m : Nat) ↦ ec76064_3062_1_514 (ec76064_3062_1_504 m)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_733 :
    Nat → Real :=
  fun (m : Nat) ↦ ec76064_3062_1_514 (ec76064_3062_1_528 m)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_737 :
    Nat → Real → Real :=
  fun (m : Nat) (K : Real) ↦ ec76064_3062_1_723 m K ec76064_3062_1_123

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_739 :
    Nat → Nat → Real :=
  fun (m p : Nat) ↦ ec76064_3062_1_351 (OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.oddH m) (ec76064_3062_1_698 m p)

omit [Fintype I] in
theorem ec76064_3062_1_743 :
    @Eq.{1} Real ec76064_3062_1_313 (ec76064_3062_1_351 ec76064_3062_1_313 ec76064_3062_1_313) :=
  @Eq.symm.{1} Real (ec76064_3062_1_351 ec76064_3062_1_313 ec76064_3062_1_313) ec76064_3062_1_313 (ec76064_3062_1_300 ec76064_3062_1_378)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_746 :
    Nat → Nat → Real :=
  fun (m p : Nat) ↦ ec76064_3062_1_150 (ec76064_3062_1_684 m p) (ec76064_3062_1_398 m)

omit [Fintype I] in
theorem ec76064_3062_1_753 :
    ∀ (m p : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) p → @LT.lt.{0} Real (@Preorder.toLT.{0} Real (@PartialOrder.toPreorder.{0} Real Real.partialOrder)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@MulZeroOneClass.toMulZeroClass.{0} Real (@MonoidWithZero.toMulZeroOneClass.{0} Real (@Semiring.toMonoidWithZero.{0} Real Real.semiring)))))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@MonoidWithZero.toMonoid.{0} Real (@Semiring.toMonoidWithZero.{0} Real Real.semiring))))) (ec76064_3062_1_70 p) m) :=
  fun (m p : Nat) (hp : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) p) ↦ @ec76064_3062_1_125 (ec76064_3062_1_70 p) ec76064_3062_1_85 ec76064_3062_1_101 (@Iff.mpr (ec76064_3062_1_159 (@ec76064_3062_1_10 (@Zero.toOfNat0.{0} Real (@AddZero.toZero.{0} Real (@AddZeroClass.toAddZero.{0} Real (@AddMonoid.toAddZeroClass.{0} Real (@AddMonoidWithOne.toAddMonoid.{0} Real ec76064_3062_1_99)))))) (@Nat.cast.{0} Real ec76064_3062_1_162 p)) (@LT.lt.{0} Nat instLTNat ec76064_3062_1_82 p) (@Nat.cast_pos'.{0} Real ec76064_3062_1_99 Real.partialOrder (@IsOrderedAddMonoid.toAddLeftMono.{0} Real Real.instAddCommMonoid Real.instPreorder Real.instIsOrderedAddMonoid) Real.instZeroLEOneClass (@NeZero.charZero_one.{0} Real ec76064_3062_1_99 ec76064_3062_1_244) p) hp) m

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_779 :
    Nat → Real → Real :=
  fun (m : Nat) (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec76064_3062_1_778 m K)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_780 :
    Nat → Real → Real :=
  fun (m : Nat) (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec76064_3062_1_778 m K)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_787 :
    Nat → Nat → Real :=
  fun (m p : Nat) ↦ ec76064_3062_1_150 (ec76064_3062_1_746 m p) (ec76064_3062_1_347 m p)

omit [Fintype I] in
theorem ec76064_3062_1_790 :
    ∀ (m p : Nat), @Eq.{1} Real (ec76064_3062_1_347 m p) (ec76064_3062_1_214 (ec76064_3062_1_465 m p)) :=
  fun (m p : Nat) ↦ @Eq.trans.{1} Real (ec76064_3062_1_347 m p) (ec76064_3062_1_347 m p) (ec76064_3062_1_214 (ec76064_3062_1_465 m p)) (@Eq.refl.{1} Real (ec76064_3062_1_347 m p)) (ec76064_3062_1_204 (ec76064_3062_1_347 m p))

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_795 :
    Nat → Real → Real :=
  fun (m : Nat) (K : Real) ↦ ec76064_3062_1_723 m K (ec76064_3062_1_568 K)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_814 :
    Nat → Nat → Real :=
  fun (m p : Nat) ↦ ec76064_3062_1_395 (ec76064_3062_1_739 m p) (ec76064_3062_1_464 m)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_843 :
    Nat → Nat → Real :=
  fun (m p : Nat) ↦ ec76064_3062_1_395 (ec76064_3062_1_814 m p) (ec76064_3062_1_347 m p)

omit [Fintype I] in
theorem ec76064_3062_1_848 :
    ∀ (m : Nat) (K : Real), @LE.le.{0} Real Real.instLE (Real.exp (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) K (@OfNat.ofNat.{0} Nat (nat_lit 20) (instOfNatNat (nat_lit 20))))) (@Nat.cast.{0} Real Real.instNatCast m) → @LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) (ec76064_3062_1_364 K) (ec76064_3062_1_444 m) :=
  fun (m : Nat) (K : Real) (hm : @LE.le.{0} Real Real.instLE (Real.exp (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) K (@OfNat.ofNat.{0} Nat (nat_lit 20) (instOfNatNat (nat_lit 20))))) (@Nat.cast.{0} Real Real.instNatCast m)) ↦ @ec76064_3062_1_1 (ec76064_3062_1_364 K) (ec76064_3062_1_116 m) (ec76064_3062_1_444 m) (@Iff.mpr (ec76064_3062_1_53 (ec76064_3062_1_364 K) (ec76064_3062_1_116 m)) (ec76064_3062_1_53 (ec76064_3062_1_374 K) (ec76064_3062_1_73 m)) (@Real.le_log_iff_exp_le (ec76064_3062_1_364 K) (ec76064_3062_1_73 m) (ec76064_3062_1_588 m K hm)) hm) (OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.odd_lower m)

omit [Fintype I] in
theorem ec76064_3062_1_875 :
    ∀ (m p : Nat) (K : Real), @LE.le.{0} Real Real.instLE (Real.exp (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) K (@OfNat.ofNat.{0} Nat (nat_lit 20) (instOfNatNat (nat_lit 20))))) (@Nat.cast.{0} Real Real.instNatCast m) → @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) p → @LT.lt.{0} Real (@Preorder.toLT.{0} Real ec76064_3062_1_56) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real ec76064_3062_1_58))) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@MulZeroClass.toMul.{0} Real ec76064_3062_1_58)) (ec76064_3062_1_390 m) (ec76064_3062_1_347 m p)) :=
  fun (m p : Nat) (K : Real) (hm : @LE.le.{0} Real Real.instLE (Real.exp (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) K (@OfNat.ofNat.{0} Nat (nat_lit 20) (instOfNatNat (nat_lit 20))))) (@Nat.cast.{0} Real Real.instNatCast m)) (hp : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) p) ↦ @mul_pos.{0} Real ec76064_3062_1_58 (ec76064_3062_1_390 m) (ec76064_3062_1_347 m p) ec76064_3062_1_56 ec76064_3062_1_85 (@ec76064_3062_1_125 (ec76064_3062_1_73 m) ec76064_3062_1_85 ec76064_3062_1_101 (ec76064_3062_1_588 m K hm) ec76064_3062_1_95) (ec76064_3062_1_753 m p hp)

omit [Fintype I] in
theorem ec76064_3062_1_1157 :
    ∀ (m : Nat) (K : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K → @LE.le.{0} Real Real.instLE (Real.exp (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) K (@OfNat.ofNat.{0} Nat (nat_lit 20) (instOfNatNat (nat_lit 20))))) (@Nat.cast.{0} Real Real.instNatCast m) → ec76064_3062_1_197 (OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.oddH m) ec76064_3062_1_131 → False :=
  fun (m : Nat) (K : Real) (hK : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K) (hm : @LE.le.{0} Real Real.instLE (Real.exp (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) K (@OfNat.ofNat.{0} Nat (nat_lit 20) (instOfNatNat (nat_lit 20))))) (@Nat.cast.{0} Real Real.instNatCast m)) (a : ec76064_3062_1_197 (OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.oddH m) ec76064_3062_1_131) ↦ ec76064_3062_1_187 (ec76064_3062_1_1074 m K (@Mathlib.Tactic.Linarith.add_lt_of_le_of_neg.{0} Real Real.semiring Real.partialOrder Real.instIsStrictOrderedRing (ec76064_3062_1_559 K) (ec76064_3062_1_239 (ec76064_3062_1_610 m) (ec76064_3062_1_1156 m K)) ec76064_3062_1_229 (@Mathlib.Tactic.Linarith.add_nonpos.{0} Real Real.semiring Real.partialOrder Real.instIsOrderedRing (ec76064_3062_1_610 m) (ec76064_3062_1_1156 m K) (@Mathlib.Tactic.Linarith.mul_nonpos.{0} Real Real.instRing Real.partialOrder Real.instIsOrderedRing (ec76064_3062_1_408 m) ec76064_3062_1_373 (@ec76064_3062_1_83 (OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.oddH m) ec76064_3062_1_131 a) (@ec76064_3062_1_403 ec76064_3062_1_373 (nat_lit 0) (nat_lit 2) ec76064_3062_1_396 ec76064_3062_1_540 ec76064_3062_1_27)) (@ec76064_3062_1_83 (ec76064_3062_1_364 K) (ec76064_3062_1_444 m) (ec76064_3062_1_848 m K hm))) (@Mathlib.Tactic.Linarith.sub_neg_of_lt.{0} Real Real.instRing Real.partialOrder Real.instIsOrderedRing ec76064_3062_1_279 (ec76064_3062_1_384 K) (@pow_pos.{0} Real Real.instMonoidWithZero Real.partialOrder K ec76064_3062_1_85 Real.instZeroLEOneClass (@ec76064_3062_1_201 K fun (a : ec76064_3062_1_197 K ec76064_3062_1_131) ↦ ec76064_3062_1_187 (@Eq.mp.{0} (ec76064_3062_1_159 (ec76064_3062_1_833 K) ec76064_3062_1_286) (ec76064_3062_1_296 ec76064_3062_1_286) (@ec76064_3062_1_23 (ec76064_3062_1_833 K) ec76064_3062_1_131 (fun (_a : Real) ↦ ec76064_3062_1_159 _a ec76064_3062_1_286) (@Mathlib.Tactic.Ring.of_eq.{1} Real (ec76064_3062_1_833 K) ec76064_3062_1_131 ec76064_3062_1_284 (@ec76064_3062_1_19 (ec76064_3062_1_781 K) (ec76064_3062_1_757 K) (ec76064_3062_1_490 K) (ec76064_3062_1_758 K) ec76064_3062_1_284 (@ec76064_3062_1_19 ec76064_3062_1_728 ec76064_3062_1_486 (ec76064_3062_1_402 K) (ec76064_3062_1_727 K) (ec76064_3062_1_757 K) (@ec76064_3062_1_9 ec76064_3062_1_522 ec76064_3062_1_498 ec76064_3062_1_438 ec76064_3062_1_487 ec76064_3062_1_486 (@ec76064_3062_1_33 ec76064_3062_1_522 (nat_lit 10) (@ec76064_3062_1_145 ec76064_3062_1_522 (nat_lit 10) ec76064_3062_1_354)) (@Mathlib.Tactic.Ring.Common.neg_congr.{0} Real Real.commRing ec76064_3062_1_317 ec76064_3062_1_503 ec76064_3062_1_487 (@ec76064_3062_1_33 ec76064_3062_1_317 (nat_lit 1) (@ec76064_3062_1_145 ec76064_3062_1_317 (nat_lit 1) ec76064_3062_1_154)) (@ec76064_3062_1_60 ec76064_3062_1_270 ec76064_3062_1_284 ec76064_3062_1_227 ec76064_3062_1_284 ec76064_3062_1_821 ec76064_3062_1_42)) (@ec76064_3062_1_39 ec76064_3062_1_283 ec76064_3062_1_284 ec76064_3062_1_487 ec76064_3062_1_486 ec76064_3062_1_284 ec76064_3062_1_486 (@ec76064_3062_1_26 ec76064_3062_1_283 ec76064_3062_1_227 ec76064_3062_1_284 ec76064_3062_1_226 ec76064_3062_1_284 ec76064_3062_1_486 (@Mathlib.Meta.NormNum.IsInt.to_raw_eq.{0} Real (ec76064_3062_1_311 ec76064_3062_1_283 ec76064_3062_1_227) (Int.negOfNat (nat_lit 10)) ec76064_3062_1_133 (@Mathlib.Meta.NormNum.isInt_mul.{0} Real ec76064_3062_1_133 ec76064_3062_1_359 ec76064_3062_1_283 ec76064_3062_1_227 (Int.ofNat (nat_lit 10)) (Int.negOfNat (nat_lit 1)) (Int.negOfNat (nat_lit 10)) (ec76064_3062_1_79 ec76064_3062_1_359) ec76064_3062_1_478 ec76064_3062_1_225 (@Eq.refl.{1} Int (Int.negOfNat (nat_lit 10))))) (ec76064_3062_1_7 ec76064_3062_1_283) ec76064_3062_1_505) (ec76064_3062_1_22 ec76064_3062_1_487) ec76064_3062_1_505)) (@ec76064_3062_1_14 K (ec76064_3062_1_727 K) ec76064_3062_1_131 ec76064_3062_1_284 (ec76064_3062_1_727 K) (ec76064_3062_1_940 K) ec76064_3062_1_458 (@ec76064_3062_1_41 (ec76064_3062_1_727 K) ec76064_3062_1_284 ec76064_3062_1_284 (ec76064_3062_1_727 K) ec76064_3062_1_42 (ec76064_3062_1_24 (ec76064_3062_1_727 K)))) (@ec76064_3062_1_328 (ec76064_3062_1_727 K) (ec76064_3062_1_727 K) ec76064_3062_1_226 (ec76064_3062_1_30 (ec76064_3062_1_727 K)))) (@ec76064_3062_1_14 ec76064_3062_1_376 ec76064_3062_1_498 K (ec76064_3062_1_727 K) (ec76064_3062_1_758 K) (@ec76064_3062_1_33 ec76064_3062_1_376 (nat_lit 10) ec76064_3062_1_541) (ec76064_3062_1_940 K) (@ec76064_3062_1_41 ec76064_3062_1_498 (ec76064_3062_1_727 K) (ec76064_3062_1_722 K) (ec76064_3062_1_758 K) (@ec76064_3062_1_60 (ec76064_3062_1_596 K) ec76064_3062_1_284 (ec76064_3062_1_586 K) ec76064_3062_1_284 (@ec76064_3062_1_77 K ec76064_3062_1_274 ec76064_3062_1_270 ec76064_3062_1_227 ec76064_3062_1_821) ec76064_3062_1_42) (@ec76064_3062_1_328 (ec76064_3062_1_722 K) (ec76064_3062_1_722 K) ec76064_3062_1_283 (ec76064_3062_1_30 (ec76064_3062_1_722 K))))) (@ec76064_3062_1_6 ec76064_3062_1_226 (ec76064_3062_1_727 K) ec76064_3062_1_283 (ec76064_3062_1_722 K) ec76064_3062_1_284 (@ec76064_3062_1_174 (ec76064_3062_1_405 ec76064_3062_1_283) (nat_lit 0) (@ec76064_3062_1_388 ec76064_3062_1_226 ec76064_3062_1_283 (Int.negOfNat (nat_lit 10)) (Int.ofNat (nat_lit 10)) (Int.ofNat (nat_lit 0)) ec76064_3062_1_355 (ec76064_3062_1_170 (Int.negOfNat (nat_lit 10))) ec76064_3062_1_478 ec76064_3062_1_67)) (@ec76064_3062_1_6 (ec76064_3062_1_596 K) ec76064_3062_1_284 (ec76064_3062_1_586 K) ec76064_3062_1_284 ec76064_3062_1_284 (ec76064_3062_1_428 K ec76064_3062_1_274 ec76064_3062_1_831) ec76064_3062_1_338))) ec76064_3062_1_458)) (@ec76064_3062_1_113 (ec76064_3062_1_239 ec76064_3062_1_662 (ec76064_3062_1_402 K)) (ec76064_3062_1_490 K) ec76064_3062_1_286 (@ec76064_3062_1_113 ec76064_3062_1_662 (ec76064_3062_1_402 K) ec76064_3062_1_286 (@Mathlib.Tactic.Linarith.mul_neg.{0} Real Real.instRing Real.partialOrder Real.instIsStrictOrderedRing ec76064_3062_1_438 ec76064_3062_1_376 (@neg_neg_of_pos.{0} Real Real.instAddCommGroup Real.partialOrder Real.instIsOrderedAddMonoid ec76064_3062_1_317 (@Mathlib.Tactic.Linarith.zero_lt_one.{0} Real Real.semiring Real.partialOrder Real.instIsStrictOrderedRing)) (@ec76064_3062_1_403 ec76064_3062_1_376 (nat_lit 0) (nat_lit 10) ec76064_3062_1_396 ec76064_3062_1_541 ec76064_3062_1_27)) (@ec76064_3062_1_83 K ec76064_3062_1_131 a)) (@ec76064_3062_1_83 ec76064_3062_1_376 K hK)))) ec76064_3062_1_94))))

omit [Fintype I] in
theorem ec76064_3062_1_1158 :
    ∀ (m : Nat) (K : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K → @LE.le.{0} Real Real.instLE (Real.exp (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) K (@OfNat.ofNat.{0} Nat (nat_lit 20) (instOfNatNat (nat_lit 20))))) (@Nat.cast.{0} Real Real.instNatCast m) → @LT.lt.{0} Real (@Preorder.toLT.{0} Real (@PartialOrder.toPreorder.{0} Real (@LinearOrder.toPartialOrder.{0} Real Real.linearOrder))) ec76064_3062_1_131 (OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.oddH m) :=
  fun (m : Nat) (K : Real) (hK : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K) (hm : @LE.le.{0} Real Real.instLE (Real.exp (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) K (@OfNat.ofNat.{0} Nat (nat_lit 20) (instOfNatNat (nat_lit 20))))) (@Nat.cast.{0} Real Real.instNatCast m)) ↦ @ec76064_3062_1_201 (OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.oddH m) (ec76064_3062_1_1157 m K hK hm)

omit [Fintype I] in
theorem ec76064_3062_1_1160 :
    ∀ (m p : Nat) (K : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K → @LE.le.{0} Real Real.instLE (Real.exp (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) K (@OfNat.ofNat.{0} Nat (nat_lit 20) (instOfNatNat (nat_lit 20))))) (@Nat.cast.{0} Real Real.instNatCast m) → @LT.lt.{0} Real (@Preorder.toLT.{0} Real (@PartialOrder.toPreorder.{0} Real Real.partialOrder)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@MulZeroOneClass.toMulZeroClass.{0} Real (@MonoidWithZero.toMulZeroOneClass.{0} Real (@GroupWithZero.toMonoidWithZero.{0} Real ec76064_3062_1_140)))))) (ec76064_3062_1_551 m p) → @LT.lt.{0} Real (@Preorder.toLT.{0} Real (@PartialOrder.toPreorder.{0} Real Real.partialOrder)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@MulZeroOneClass.toMulZeroClass.{0} Real (@MonoidWithZero.toMulZeroOneClass.{0} Real (@GroupWithZero.toMonoidWithZero.{0} Real ec76064_3062_1_140)))))) (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real (@GroupWithZero.toDivInvMonoid.{0} Real ec76064_3062_1_140))) (OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.oddH m) (ec76064_3062_1_551 m p)) :=
  fun (m p : Nat) (K : Real) (hK : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K) (hm : @LE.le.{0} Real Real.instLE (Real.exp (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) K (@OfNat.ofNat.{0} Nat (nat_lit 20) (instOfNatNat (nat_lit 20))))) (@Nat.cast.{0} Real Real.instNatCast m)) ↦ @ec76064_3062_1_482 (OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.oddH m) (ec76064_3062_1_551 m p) (ec76064_3062_1_1158 m K hK hm)

omit [Fintype I] in
theorem ec76064_3062_1_1161 :
    ∀ (m p : Nat) (K : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K → @LE.le.{0} Real Real.instLE (Real.exp (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) K (@OfNat.ofNat.{0} Nat (nat_lit 20) (instOfNatNat (nat_lit 20))))) (@Nat.cast.{0} Real Real.instNatCast m) → @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) p → @LT.lt.{0} Real (@Preorder.toLT.{0} Real (@PartialOrder.toPreorder.{0} Real Real.partialOrder)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@MulZeroOneClass.toMulZeroClass.{0} Real (@MonoidWithZero.toMulZeroOneClass.{0} Real (@GroupWithZero.toMonoidWithZero.{0} Real ec76064_3062_1_140)))))) (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real (@GroupWithZero.toDivInvMonoid.{0} Real ec76064_3062_1_140))) (OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.oddH m) (ec76064_3062_1_551 m p)) :=
  fun (m p : Nat) (K : Real) (hK : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K) (hm : @LE.le.{0} Real Real.instLE (Real.exp (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) K (@OfNat.ofNat.{0} Nat (nat_lit 20) (instOfNatNat (nat_lit 20))))) (@Nat.cast.{0} Real Real.instNatCast m)) (hp : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) p) ↦ ec76064_3062_1_1160 m p K hK hm (ec76064_3062_1_875 m p K hm hp)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_1311 :
    Nat → Real → Real :=
  fun (m : Nat) (K : Real) ↦ ec76064_3062_1_531 m K

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_1312 :
    Nat → Real → Real :=
  fun (m : Nat) (K : Real) ↦ ec76064_3062_1_704 m K

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_1323 :
    Nat → Real → Real :=
  fun (m : Nat) (K : Real) ↦ ec76064_3062_1_778 m K

-- See LongJets'.weaken in Stronger.
lemma weaken {D δ : ℝ} (h : AtScale' I m p D L H δ) : AtScale I m p D L H δ := by
  intro k _ R _ _ _ S hS A _ hA
  exact h k S hS S subset_rfl (by
    refine ⟨1, by omega, fun n => ?_⟩
    rw [one_mul, Nat.succ_mul]
    exact Nat.le_add_left _ _) hA

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_3 :
    Real → Real :=
  fun (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true B

omit [Fintype I] in
theorem ec76064_4235_1_4 :
    ∀ (K : Real) (n : Nat), @Eq.{1} Bool (Nat.ble (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) K → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) K n)) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) K → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) K n)) (And (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) K n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true K))) (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) K → @LE.le.{0} Real Real.instLE K (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) K n) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))))) :=
  fun (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.true K

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_8 :
    Real → Real :=
  fun (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false K

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_11 :
    Real → Real :=
  fun (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true K

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_14 :
    Real → Real :=
  fun (H : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true H

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_19 :
    Real → Real :=
  fun (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false B

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_31 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_33 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_35 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 5) (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_36 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 2) (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_38 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 10) (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_39 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 10) (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_54 :
    Real → Real :=
  fun (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec76064_4235_1_11 K)

omit [Fintype I] in
theorem ec76064_4235_1_64 :
    ∀ (L : Nat), (@LE.le.{0} Real Real.instLE (ec76064_4235_1_34 L) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero → False) → @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec76064_4235_1_34 L) :=
  fun (L : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec76064_4235_1_34 L) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_69 :
    Nat → Real :=
  fun (L : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec76064_4235_1_34 L)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_71 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec76064_4235_1_31

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_74 :
    Real → Real :=
  fun (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec76064_4235_1_42 K)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_75 :
    Nat → Real → Real :=
  fun (L : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec76064_4235_1_69 L)

omit [Fintype I] in
theorem ec76064_4235_1_78 :
    ∀ (L : Nat) (A B : Prop), (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec76064_4235_1_34 L) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero → A → B) → A → OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec76064_4235_1_34 L) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero → B :=
  fun (L : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.skipGuard (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec76064_4235_1_34 L) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero)

omit [Fintype I] in
theorem ec76064_4235_1_82 :
    ∀ (L : Nat) (a b : Real), (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec76064_4235_1_34 L) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero → @LE.le.{0} Real Real.instLE a b) → @LT.lt.{0} Real Real.instLT b a → OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec76064_4235_1_34 L) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero → False :=
  fun (L : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec76064_4235_1_34 L) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero)

omit [Fintype I] in
theorem ec76064_4235_1_83 :
    ∀ (L : Nat) (B : Real), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec76064_4235_1_34 L) → @LE.le.{0} Real Real.instLE (ec76064_4235_1_34 L) B → @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero B :=
  fun (L : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec76064_4235_1_34 L) B

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_92 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec76064_4235_1_68

omit [Fintype I] in
theorem ec76064_4235_1_118 :
    ∀ (K : Real), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) K → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) K ec76064_4235_1_61)) (And (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) K ec76064_4235_1_61)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec76064_4235_1_61 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true K))) (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) K → @LE.le.{0} Real Real.instLE K (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) K ec76064_4235_1_61) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)))) :=
  fun (K : Real) ↦ (ec76064_4235_1_4 K ec76064_4235_1_61 (@Eq.refl.{1} Bool Bool.true)).2

omit [Fintype I] in
theorem ec76064_4235_1_122 :
    ∀ (K : Real), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) K ec76064_4235_1_44)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec76064_4235_1_44 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true K)) :=
  fun (K : Real) ↦ (ec76064_4235_1_4 K ec76064_4235_1_44 (@Eq.refl.{1} Bool Bool.true)).2.2.1

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_129 :
    Nat → Real → Real :=
  fun (L : Nat) (H : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec76064_4235_1_121 L H)

omit [Fintype I] in
theorem ec76064_4235_1_136 :
    ∀ (L : Nat), @LE.le.{0} Real (@Preorder.toLE.{0} Real (@PartialOrder.toPreorder.{0} Real Real.partialOrder)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@AddZero.toZero.{0} Real (@AddZeroClass.toAddZero.{0} Real (@AddMonoid.toAddZeroClass.{0} Real (@AddMonoidWithOne.toAddMonoid.{0} Real ec76064_4235_1_52)))))) (@Nat.cast.{0} Real (@AddMonoidWithOne.toNatCast.{0} Real ec76064_4235_1_52) (OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.reserve L)) :=
  fun (L : Nat) ↦ ec76064_4235_1_130 (OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.reserve L)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_150 :
    Real → Real :=
  fun (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec76064_4235_1_141 K)

omit [Fintype I] in
theorem ec76064_4235_1_158 :
    ∀ (B : Real), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (Real.exp (ec76064_4235_1_148 B))) (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec76064_4235_1_148 B))) (ec76064_4235_1_148 B)) :=
  fun (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec76064_4235_1_148 B)

omit [Fintype I] in
theorem ec76064_4235_1_161 :
    ∀ (B : Real), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (Real.exp (ec76064_4235_1_148 B)) :=
  fun (B : Real) ↦ (ec76064_4235_1_158 B).1

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_162 :
    Real → Real :=
  fun (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec76064_4235_1_148 B)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_165 :
    Real → Real :=
  fun (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec76064_4235_1_145 K)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_166 :
    Real → Real :=
  fun (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec76064_4235_1_147 K)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_168 :
    Real → Real :=
  fun (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec76064_4235_1_144 K)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_171 :
    Real → Real :=
  fun (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec76064_4235_1_152 B)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_172 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec76064_4235_1_149

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_175 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true ec76064_4235_1_149

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_177 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec76064_4235_1_154

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_178 :
    Real → Real :=
  fun (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec76064_4235_1_165 K)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_180 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true ec76064_4235_1_154

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_185 :
    Real → Real :=
  fun (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec76064_4235_1_179 K)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_189 :
    Real → Real :=
  fun (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec76064_4235_1_176 K)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_264 :
    Real → Real :=
  fun (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec76064_4235_1_251 K)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_265 :
    Real → Real :=
  fun (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec76064_4235_1_252 K)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_277 :
    Real → Real :=
  fun (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec76064_4235_1_263 K)

omit [Fintype I] in
theorem ec76064_4235_1_307 :
    @LT.lt.{0} Real (@Preorder.toLT.{0} Real (@PartialOrder.toPreorder.{0} Real Real.partialOrder)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real Real.semiring)))) ec76064_4235_1_68 :=
  @Mathlib.Meta.Positivity.pos_of_isNat.{0} Real ec76064_4235_1_68 (nat_lit 1) Real.semiring Real.partialOrder Real.instIsOrderedRing Real.instNontrivial (@ec76064_4235_1_76 ec76064_4235_1_68 (nat_lit 1) (@Nat.cast_one.{0} Real ec76064_4235_1_52)) (@Eq.refl.{1} Bool (ec76064_4235_1_72 (nat_lit 1)))

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_319 :
    Nat → Real → Real :=
  fun (L : Nat) (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec76064_4235_1_308 L K)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_335 :
    Nat → Real → Real → Real :=
  fun (L : Nat) (H K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec76064_4235_1_333 L H K)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_664 :
    Nat → Real → Real :=
  fun (L : Nat) (H : Real) ↦ ec76064_4235_1_121 L H

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_666 :
    Nat → Real → Real → Real :=
  fun (L : Nat) (H K : Real) ↦ ec76064_4235_1_333 L H K

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_669 :
    Nat → Real → Real → Real :=
  fun (L : Nat) (H K : Real) ↦ ec76064_4235_1_335 L H K

omit [Fintype I] in
theorem ec76064_4235_1_678 :
    ∀ (L : Nat) (H K : Real), Not (ec76064_4235_1_25 (ec76064_4235_1_332 L H K) (ec76064_4235_1_147 K)) → @LT.lt.{0} Real Real.instLT (ec76064_4235_1_147 K) (ec76064_4235_1_332 L H K) :=
  fun (L : Nat) (H K : Real) (h : Not (ec76064_4235_1_25 (ec76064_4235_1_332 L H K) (ec76064_4235_1_147 K))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe (ec76064_4235_1_332 L H K) (ec76064_4235_1_147 K) h

omit [Fintype I] in
theorem ec76064_4235_1_679 :
    ∀ (L : Nat) (H K : Real), Not (ec76064_4235_1_25 (ec76064_4235_1_332 L H K) (ec76064_4235_1_147 K)) → @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec76064_4235_1_666 L H K) :=
  fun (L : Nat) (H K : Real) (h : Not (ec76064_4235_1_25 (ec76064_4235_1_332 L H K) (ec76064_4235_1_147 K))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec76064_4235_1_147 K) (ec76064_4235_1_666 L H K) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules K ec76064_4235_1_61 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven (nat_lit 2))).1 (ec76064_4235_1_678 L H K h)

end OAI.NumberTheory.EffectiveVojta.Jacobian.Charts
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_ChartCertificate
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Rational chart polynomial with explicit thresholds

The bounds on the degrees and numbers of chart generators combine
with the explicit threshold on Witt length to produce a polynomial
admitting representatives on all charts.
-/

namespace OAI.NumberTheory.EffectiveVojta.Jacobian.Charts

open OAI.NumberTheory.Vojta.Geometry.Jacobian Count Transition
open MvPolynomial Filter Real

@[reducible] noncomputable def ec70422_944_1_1 :
    Real → Real :=
  fun (x : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false x

@[reducible] noncomputable def ec70422_944_1_96 :
    Real → Real :=
  fun (x : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec70422_944_1_86 x)

@[reducible] noncomputable def ec70422_944_1_105 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@OfNat.ofNat.{0} Real (nat_lit 2) (@instOfNatAtLeastTwo.{0} Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))

@[reducible] noncomputable def ec70422_944_1_106 :
    Real → Real :=
  fun (x : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec70422_944_1_91 x)

variable {n K : ℝ} {m : ℕ} {I : Type} [Fintype I]

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1120_1_12 :
    Real → Real :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true n

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1120_1_14 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 5) (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1120_1_15 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 4) (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1120_1_16 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 2) (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1120_1_17 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 10) (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1120_1_36 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec70422_1120_1_16

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1120_1_56 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec70422_1120_1_38

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1120_1_57 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 9) ec70422_1120_1_38

omit [Fintype I] in
theorem ec70422_1120_1_93 :
    ∀ (n : Real), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) n → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) n ec70422_1120_1_26)) (And (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) n ec70422_1120_1_26)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec70422_1120_1_26 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true n))) (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) n → @LE.le.{0} Real Real.instLE n (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) n ec70422_1120_1_26) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)))) :=
  fun (n : Real) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.true n ec70422_1120_1_26 (@Eq.refl.{1} Bool Bool.true)).2

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1120_1_97 :
    Real → Real :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec70422_1120_1_78 n)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1120_1_109 :
    Real → Real → Real :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec70422_1120_1_102 n)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1120_1_110 :
    Real → Real :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec70422_1120_1_102 n)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1120_1_125 :
    Real → Real :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec70422_1120_1_118 n)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1120_1_131 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true ec70422_1120_1_123

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1120_1_132 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@OfNat.ofNat.{0} Real (nat_lit 2) (@instOfNatAtLeastTwo.{0} Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat ec70422_1120_1_28 (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1120_1_134 :
    Real → Real :=
  fun (n : Real) ↦ ec70422_1120_1_109 n ec70422_1120_1_60

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1120_1_136 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec70422_1120_1_132

omit [Fintype I] in
theorem ec70422_1120_1_138 :
    @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (nat_lit 0) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) ec70422_1120_1_60) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 1) ec70422_1120_1_38)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec70422_1120_1_60 ec70422_1120_1_38 Bool.false (nat_lit 1) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat ec70422_1120_1_28)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1120_1_143 :
    Real → Real :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec70422_1120_1_139 n)

omit [Fintype I] in
theorem ec70422_1120_1_152 :
    @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (nat_lit 0) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) ec70422_1120_1_123) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 10) ec70422_1120_1_38)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec70422_1120_1_123 ec70422_1120_1_38 Bool.false (nat_lit 10) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1120_1_191 :
    Real → Real :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec70422_1120_1_186 n)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1120_1_192 :
    Real → Real :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec70422_1120_1_182 n)

omit [Fintype I] in
theorem ec70422_1120_1_195 :
    ∀ (n : Real), @Eq.{1} Real (@Nat.cast.{0} Real Real.instNatCast (@HMul.hMul.{0, 0, 0} Nat Nat Nat (@instHMul.{0} Nat instMulNat) ec70422_1120_1_21 (ec70422_1120_1_174 n))) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@Nat.cast.{0} Real Real.instNatCast ec70422_1120_1_21) (@Nat.cast.{0} Real Real.instNatCast (ec70422_1120_1_174 n))) :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_mul ec70422_1120_1_21 (ec70422_1120_1_174 n)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1120_1_221 :
    Real → Real :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec70422_1120_1_218 n)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1120_1_227 :
    Real → Real :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec70422_1120_1_223 n)

omit [Fintype I] in
theorem ec70422_1120_1_474 :
    ∀ (n : Real), Not (@LE.le.{0} Real Real.instLE (ec70422_1120_1_218 n) (ec70422_1120_1_118 n)) → @LT.lt.{0} Real Real.instLT (ec70422_1120_1_118 n) (ec70422_1120_1_218 n) :=
  fun (n : Real) (h : Not (@LE.le.{0} Real Real.instLE (ec70422_1120_1_218 n) (ec70422_1120_1_118 n))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe (ec70422_1120_1_218 n) (ec70422_1120_1_118 n) h

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_4 :
    Real → Real :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false n

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_33 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 3) (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_34 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 10) (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_35 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 4) (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_36 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_37 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_125 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec70422_1298_1_69

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_223 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec70422_1298_1_145

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_359 :
    Real → Real :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec70422_1298_1_323 n)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_390 :
    Real :=
  @OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc ec70422_1298_1_57)))

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_402 :
    Real → Real :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec70422_1298_1_388 n)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_408 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@OfNat.ofNat.{0} Real (nat_lit 2) (@instOfNatAtLeastTwo.{0} Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat ec70422_1298_1_66 (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_411 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec70422_1298_1_390

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_463 :
    Real → Real :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec70422_1298_1_440 n)

end OAI.NumberTheory.EffectiveVojta.Jacobian.Charts
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_SingleTargetGluing
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Single-target gluing

We choose the scales explicitly so the short-row construction and subsequent
correction turn any seed into a witness of `Obstruction.JetAgreement`.
-/

namespace OAI.NumberTheory.EffectiveVojta.Jacobian
open Gluing
open Real (exp)

@[reducible] noncomputable def ec30303_784_1_41 :
    Real → Real :=
  ec30303_784_1_8 ec30303_784_1_25

end OAI.NumberTheory.EffectiveVojta.Jacobian
end


