-- Prove2me | Definitions.hex_d7.hex_26.Def_OAIQ846ER006
-- name    : OAIQ846ER006
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T14:29:18.83853+00:00
-- url     : https://prove2.me/theorems/d72638b7-e71c-5d91-95ba-91c36dd3bcf9
-- title:
--   Definitions bundle OAIQ846ER006 of the split of OpenAI, The extended Riemann hypothesis for Dedekind zeta functions
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.ExtendedRiemannHypothesis.exists_heckeLFunction`, `OAI.NumberTheory.ExtendedRiemannHypothesis.exists_artinLFunction` and `OAI.NumberTheory.ERH.extended_riemann_hypothesis`, carved from OpenAI's openai/math development (OpenAI, *The extended Riemann hypothesis for Dedekind zeta functions*, OpenAI Math Release, December 11, 2026, result family 384, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 1477 declarations of OpenAI's Lean: 1458 definitions, 3 inductive types or structures, 1 instance and 15 theorems. The definitions and types are `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size.ec11169_3888_1_10`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size.ec11169_3888_1_59`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size.ec11169_4270_1_128`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size.ec11169_4270_1_135`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size.ec11169_4270_1_136`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size.ec11169_4270_1_222`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size.ec11169_4270_1_34`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size.ec11169_4270_1_35`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size.ec11169_4270_1_36`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size.ec11169_4270_1_39`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size.ec11169_4270_1_74`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size.ec11169_4270_1_82`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size.ec11169_4874_1_117`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size.ec11169_4874_1_153`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size.ec11169_4874_1_28`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size.ec11169_4874_1_29`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size.ec11169_4874_1_30`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size.ec11169_4874_1_31`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Window.HasTemplate`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Window.OnSide`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Window.Problem`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Window.Problem.Family`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Window.Problem.Good`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Window.Problem.Test`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Window.Problem.d`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Window.Problem.err`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Window.Problem.tailBit`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Window.Scored`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Window.Series.Graded`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Window.Series.Vanishes`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Window.Series.expo`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Window.Series.pull`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Window.Term.Bounds`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Window.Term.eval`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Window.X`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Window.Y`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Window.cut`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Window.fast`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Window.fastFactor`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Window.insertWindow` and 1421 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: `ExtendedRiemannHypothesis_Clock_Upgrade_Sizing`, `ExtendedRiemannHypothesis_Clock_Window_Cancellation`, `ExtendedRiemannHypothesis_Clock_Window_Credit`, `ExtendedRiemannHypothesis_Clock_Window_Definitions`, `ExtendedRiemannHypothesis_Clock_Window_Newton`, `ExtendedRiemannHypothesis_Clock_Window_Series`, `ExtendedRiemannHypothesis_Clock_Window_Slope`, `ExtendedRiemannHypothesis_Clock_Window_Span`, `ExtendedRiemannHypothesis_Comparison_Aperture`, `ExtendedRiemannHypothesis_Comparison_CoreTest`, `ExtendedRiemannHypothesis_DigitSum_Estimates`, `ExtendedRiemannHypothesis_Label_Holds`, `ExtendedRiemannHypothesis_Label_Read`, `ExtendedRiemannHypothesis_Pressure_PL_Cvx`, `ExtendedRiemannHypothesis_Price_Basic`, `ExtendedRiemannHypothesis_Price_Height_Spec`, `ExtendedRiemannHypothesis_Price_ProductFormula`, `ExtendedRiemannHypothesis_Price_Restrict`, `ExtendedRiemannHypothesis_Primes_Digit_Basic`, `ExtendedRiemannHypothesis_Primes_Digit_Width`, `ExtendedRiemannHypothesis_Read_Cost`, `ExtendedRiemannHypothesis_Read_FreshCost`, `ExtendedRiemannHypothesis_Read_Mask`, `ExtendedRiemannHypothesis_Read_Profile`, `Transcendence_Tensor_Flat_Geometry`, `Transcendence_Tensor_Layout`, `Transcendence_Tensor_Layout_Basic`, `Transcendence_Tensor_Layout_Restrictions`, `Transcendence_Tensor_Price`.
--
--   **Imports.** It imports the bundles `OAIQ846ER000` and `OAIQ846ER001` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ846ER013`, `OAIQ846ER015`, `OAIQ846ER017`, `OAIQ846ER018`, `OAIQ846ER020`, `OAIQ846ER021`, `OAIQ846ER022`, `OAIQ846ER023` and `OAIQ846ER046`; the statements `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.solve_q846`, `OAI.NumberTheory.ExtendedRiemannHypothesis.ColdPrice.exists_pf_q846` and `OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Secant.price_secant_q846`.
-- source:
--   OpenAI, The extended Riemann hypothesis for Dedekind zeta functions, OpenAI Math Release, December 11, 2026, https://github.com/openai/math (result family 384; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/The-extended-Riemann-hypothesis-for-Dedekind-zeta-functions-December-11-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/NumberTheory at commit 0a7d702

import Lean
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.BigOperators.Group.List.Lemmas
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Ring.Multiset
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.GradedMonoid
import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Group.Submonoid.BigOperators
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Pi
import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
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
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.List.Nodup
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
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
import Mathlib.Tactic.NoncommRing
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.Order.WithTop
import Definitions.hex_2a.hex_6c.Def_OAIQ846ER000
import Definitions.hex_5a.hex_23.Def_OAIQ846ER001

section
-- module Solutions.OAIQ846ER.Transcendence_Tensor_Layout
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Layouts for finite tensors

Our tensors are arrays `X → K` where `X` is typically built from products,
dependent function types, etc. The layout describes how to interpret `X` as
a product over sites, while retaining convenient indices.

For example the same matrix `T : A × B → K` can live at sites `s,t` with
layout `(Layout.atom s A).prod (Layout.atom t B)`, including when the
sites coincide. `L.rel s x y` says `x,y` agree at site `s`; these tests are
usually easy by simp. Thus we can move, regroup, tensor, etc., without
depending on heterogeneous equalities.

For nonempty `X` the conditions mean `X` is exactly a product over sites:
the map into the product of the site quotients is bijective. We permit empty
tensor formats even on the empty site set (where this description need not
hold). We permit infinite site sets; a finite tensor format then has finite
layout support.

This file gives the definitions including restrictions and some basic API.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor

variable {S S' X Y Z I K : Type}

namespace Layout

abbrev pow (L : Layout S X) (n : ℕ) : Layout S (Fin n → X) := pi (fun _ => L)

abbrev wire (s t : S) (X : Type) := (atom s X).prod (atom t X)

variable (L : Layout S X) (M : Layout S Y)

/-- Restriction in the direction `T` → `U`: apply a product of site-local
linear maps to `T`. For finite formats (as intended) `∑ᶠ` is just `∑`.
Using `∑ᶠ` keeps this definition independent of choices of `Fintype`s. -/
def Res (L : Layout S X) [CommSemiring K] (T : X → K)
    (M : Layout S Y) (U : Y → K) : Prop :=
  ∃ f : X × Y → K, (L.prod M).Pure f ∧ ∀ y, U y = ∑ᶠ x, T x * f (x,y)

end Layout

/-! ## Tensor products -/

@[simp] theorem tpi_apply [Fintype I] {A : I → Type} [CommMonoid K]
    (T : ∀ i, A i → K) (x : ∀ i, A i) :
    tpi T x = ∏ i, T i (x i) := rfl

/-! ## Shared labels -/

open Classical

end OAI.NumberTheory.Transcendence.Tensor
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Tensor_Price
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Tensor price bounds

We use a **synthetic supply** predicate `TP` for tensor price upper bounds,
rather than committing to a particular dual price function.

Roughly, `TP L T p` means that tensor powers can be supplied by short sums of
wire networks at asymptotic cost at most `p` per copy. This is deliberately a
weak requirement. Each summand can have its own wires, cost allocation,
auxiliary sites and local tensors. Restrictions are exact but the magnitudes
and fields of definition of coefficients are not controlled.

This module defines the predicate and associated data. Rules (including
sharp sum bounds) and obstructions are developed separately.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor

variable {S X : Type}

namespace Wires

variable (W : Wires S)

def layout : Layout S W.Index :=
  Layout.pi fun i => Layout.wire (W.src i) (W.dst i) (W.alphabet i)

def tensor (K : Type) [CommSemiring K] : W.Index → K :=
  tpi fun i => wire (W.alphabet i) K

end Wires

variable [Dist S]

/-- Exact restriction of wires costing at most `p`. -/
def Supply (L : Layout S X) (T : X → ℂ) (p : ℝ) : Prop :=
  ∃ W : Wires S, W.cost ≤ p ∧ W.layout.Res (W.tensor ℂ) L T

/-- Short sum of exact supplies; `r` is the log-cardinality budget (bits). -/
def ShortSupply (L : Layout S X) (T : X → ℂ) (p r : ℝ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (U : I → X → ℂ),
    (Fintype.card I : ℝ) ≤ (2 : ℝ)^r ∧ (∀ i, Supply L (U i) p) ∧ T = ∑ i, U i

/-- Tensor price upper bound, via asymptotic supply. -/
def TP (L : Layout S X) (T : X → ℂ) (p : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in Filter.atTop,
    ShortSupply (L.pow n) (tpow T n) ((p + ε) * n) (ε * n)

end OAI.NumberTheory.Transcendence.Tensor
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Tensor_Layout_Basic
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Layout operations, locality and product decomposition -/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Layout

variable {S S' S'' X Y Z I K : Type}
variable {A : I → Type}
variable (L : Layout S X) (M : Layout S Y) (N : Layout S Z) (D : ∀ i, Layout S (A i))

/-! ## Supports -/

/-! ## Map identities -/

/-! ## Local maps -/

section
variable {L M N D}

theorem At.then_apply {s : S} {f : X → Y} (hf : L.At s f) (g : Y → Z) :
    L.At s (fun x => g (f x)) := fun _ _ e => congrArg g (hf _ _ e)

end

/-! ## Decomposition into site indices -/

end OAI.NumberTheory.Transcendence.Tensor.Layout
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Label_Holds
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.instCoeFunForallPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.instFiniteSpace _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open OAI.NumberTheory.Transcendence.Tensor

namespace View
variable {E : Type}

variable {E' X Y Z : Type}

variable {V W : View Plane E} {s : Plane} {x : E → X} {y : E → Y}

namespace Holds

lemma of_fiber (hx : V.Holds s x) (h : ∀ e e', x e = x e' → y e = y e') :
    V.Holds s y :=
  hx.combine hx fun _ _ e _ => h _ _ e

lemma map (hx : V.Holds s x) (f : X → Y) : V.Holds s (fun e => f (x e)) :=
  hx.of_fiber fun _ _ e => congrArg f e

end Holds

end View
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Primes_Digit_Width
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Width API

The second argument of `WidthLE` is the *log* width. As in the manuscript's
“Widths and representatives”, bounds concern all the embeddings. We allow
negative log width in this predicate alone; when using a nonnegative budget,
impose nonnegativity separately.
-/

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

namespace WidthLE

section Semiring

variable {R : Type*} [Semiring R] {x y : R} {h k : ℝ}

lemma mono (hx : WidthLE x h) (h' : h ≤ k) : WidthLE x k :=
  fun σ => (hx σ).trans (Real.exp_le_exp.mpr h')

end Semiring

end WidthLE

open NumberField

end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Primes_Digit_Basic
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instAlgebra _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Generator and representative estimates for the digit prime

If `i*t ≤ j`, `P.quotPow j i t` is the integral quotient
`β_j / β_i ^ t`. This covers, for example, quotients by powers of `α`.
We give its log-width bound with error term `(t+1)*P.C`.
For the case `t = 1`, see `P.quot j i`.

We also include `P.div j x` (exact division by `β_j` for divisible inputs).
-/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime

open NumberField

variable {K : Type} [Field K] [NumberField K] (P : DigitPrime K)

lemma width_rep (j) (x) : WidthLE (P.rep j x) (j * P.c + P.C) :=
  P.width_rep' j x

lemma width_β (j) : WidthLE (P.β j) (j * P.c + P.C) :=
  P.width_β' j

lemma β_ne_zero (j) : P.β j ≠ 0 := by
  rw [Ne, ← Ideal.span_singleton_eq_bot, P.span_β]
  exact pow_ne_zero _ P.p.ne_bot

/-! ### Exact division by generator powers -/

open Classical in
/-- Division by `β_i ^ t`, exact for divisible inputs (zero otherwise). -/
def divPow (i t : ℕ) (x : 𝓞 K) : 𝓞 K :=
  if h : P.β i ^ t ∣ x then Classical.choose h else 0

/-- Division by `β_j`, exact for divisible inputs (zero otherwise). -/
def div (j : ℕ) (x : 𝓞 K) : 𝓞 K :=
  P.divPow j 1 x

/-- Integral quotient `β_j / β_i ^ t` (for `i*t ≤ j`). -/
def quotPow (j i t : ℕ) : 𝓞 K :=
  P.divPow i t (P.β j)

end OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Clock_Upgrade_Sizing
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Sizing calculations for upgrading high digits

For fixed exponent `C`, the seeds have some polynomial bounds (with respect to `m`, or
even its log). Also we want a polynomial bound (possibly larger exponent `D`) on
various quantities in the final digit. Here we introduce a parameter `B`, used as the
slack parameter in the jobs. We can take it to be a sufficiently high power of log m.
In particular:

* m^C ≤ exp B, and the jobs can afford a total birth error within the high-precision
  budget.
* q-adic depth `r` * slots (both determined by B and other parameters) fits in j.
* Using a correction small on the scale of a job (`Job.widthGoal`), then scaling,
  yields a log width less than the digit-index scale by a margin of many log B and even of B.

Many growth estimates use the `scl` tactic.
-/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade

open NumberField Primes Real

variable {K : Type} [Field K] [NumberField K] {sa : ScaleParams}

namespace Size

variable {Q : DigitPrime K}
  {s : Scale Q.q sa}
  {C : ℕ}

section

variable {M : ℝ} (lo : 1000 * (Q.q : ℝ) ≤ M) (hi : M ≤ (s.m : ℝ) ^ C)

@[reducible] noncomputable def ec11169_3888_1_10 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 2) (nat_lit 1)

@[reducible] noncomputable def ec11169_3888_1_59 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true ec11169_3888_1_48

@[reducible] noncomputable def ec11169_4270_1_34 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 15625) (nat_lit 1)

@[reducible] noncomputable def ec11169_4270_1_35 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (nat_lit 1)

@[reducible] noncomputable def ec11169_4270_1_36 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 1000000) (nat_lit 1)

@[reducible] noncomputable def ec11169_4270_1_39 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (nat_lit 1)

@[reducible] noncomputable def ec11169_4270_1_74 :
    Nat → Real :=
  fun (nw : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec11169_4270_1_40 nw)

@[reducible] noncomputable def ec11169_4270_1_82 :
    Nat → Real :=
  fun (nb : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec11169_4270_1_37 nb)

@[reducible] noncomputable def ec11169_4270_1_128 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec11169_4270_1_86

@[reducible] noncomputable def ec11169_4270_1_135 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec11169_4270_1_86

@[reducible] noncomputable def ec11169_4270_1_136 :
    Nat → Real :=
  fun (nw : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec11169_4270_1_74 nw)

@[reducible] noncomputable def ec11169_4270_1_222 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec11169_4270_1_125

@[reducible] noncomputable def ec11169_4874_1_28 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 1000000) (nat_lit 1)

@[reducible] noncomputable def ec11169_4874_1_29 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 15625) (nat_lit 1)

@[reducible] noncomputable def ec11169_4874_1_30 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 5) (nat_lit 1)

@[reducible] noncomputable def ec11169_4874_1_31 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 2) (nat_lit 1)

@[reducible] noncomputable def ec11169_4874_1_117 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true ec11169_4874_1_64

@[reducible] noncomputable def ec11169_4874_1_153 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true ec11169_4874_1_99

end

end Size

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Clock_Window_Series
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Polarized series

We use (multivariate) Hurwitz series to do ordered factorization of polarized exponentials
in the clock construction. This gives a compact way to handle the combinatorics
of labelled slots and their square-free variables. A coefficient corresponds to
the contribution for ONE choice of slots (not a sum over choices), and is indexed
by the multiset of slot colors. Thus multiplication carries binomial factors.
The ring works integrally, including over noncommutative rings.

For comparison the univariate polynomial variant is used elsewhere
(`OAI/NumberTheory/Transcendence/Deep/Hurwitz`).
-/

section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Window

namespace Series

variable {α β R : Type*} [Ring R]

/-- Pull back the colors along a map. -/
def pull (σ : β → α) : Series α R →+ Series β R where
  toFun f := ofCoeff (fun s => coeff (s.map σ) f)
  map_zero' := rfl
  map_add' _ _ := rfl

/-- Polarized exponential. We will apply this to pairwise commuting letters `T`;
otherwise we simply multiply in one order (which can vary arbitrarily by coefficient). -/
def expo (T : α → R) : Series α R :=
  ofCoeff (fun s => (s.toList.map T).prod)

end Series

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Window
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Clock_Window_Definitions
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Factorization algorithm and template terms

This file defines:
* The Newton iteration `iterate` computing the two inverse factors at a speed threshold.
* Inverse factors `fast` and `slow` as series (the limits of this iteration).
* The window series at a speed interval and `insertWindow`, the expression for one extra
  slot, with that slot projected to fast blocks (important for peeling).
* Terms `Term` in the clock correction template, evaluated from the above.

We define the algorithm even for noncommuting letters (but the validity statements later
will only be for commuting letters).
-/

section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Window

open Series

variable {C R α : Type*} [Fintype C] [DecidableEq C] [Ring R]

local notation "Mat" => Matrix C C R
local notation "Ser" => Series α Mat

/-- Keep the blocks on one side of the speed threshold `u`, counting `n` extra slots
(used with `n` zero or one). -/
def cut (side : Side) (t : C → ℝ) (u : ℝ) (n : ℕ) : Ser →+ Ser where
  toFun f := ofCoeff fun s =>
    mask (fun i j => side.allows u (s.card + n) (t i - t j)) (coeff s f)
  map_zero' := by ext; simp
  map_add' _ _ := by ext; simp

variable (t : C → ℝ)

/-- Iterates approximating the pair `(fast, slow)` using only masks, sums/differences,
products and the polarized exponential. After `n` steps coefficients through degree
`2^n - 1` are correct.
-/
def iterate (u : ℝ) (T : α → Mat) : ℕ → Ser × Ser
  | 0 => (1, 1)
  | n + 1 =>
    let v := iterate u T n
    let err := v.1 * expo T * v.2 - 1
    ((1 - cut .fast t u 0 err) * v.1,
      v.2 * (1 - cut .slow t u 0 err))

/-- Inverse fast factor at speed threshold `u`. -/
def fast (u : ℝ) (T : α → Mat) : Ser :=
  ofCoeff fun s => coeff s (iterate t u T s.card).1

/-- Inverse slow factor at speed threshold `u`. -/
def slow (u : ℝ) (T : α → Mat) : Ser :=
  ofCoeff fun s => coeff s (iterate t u T s.card).2

/-- Window series at two thresholds `a,b`. -/
def window (a b : ℝ) (T : α → Mat) : Ser :=
  fast t a T * expo T * slow t b T

/-- Intermediate expression for the slot-insertion formula `insertWindow`,
with a constant matrix of degree one. -/
def mark (u : ℝ) (T : α → Mat) (L : Mat) : Ser :=
  cut .fast t u 1 (fast t u T * expo T * const L * slow t u T)

/-- Formula for inserting a slot into the window, using only blocks of that letter of
displacement `≥ a`. -/
def insertWindow (a b : ℝ) (T : α → Mat) (x : α) : Ser :=
  let L := mask (fun i j => a ≤ t i - t j) (T x)
  window t a b T * mark t b T L - mark t a T L * window t a b T

variable {B : ℕ}

namespace Term

/-- Evaluate a term at the given letter matrices. -/
def eval (a b : ℝ) (T : Letter B → Mat) (e : Term B) : Mat :=
  coeff e.slots (insertWindow t a b T (.pad e.pad)) *
    coeff (Multiset.replicate e.high .bit) (fast t b T) *
    (if e.extra then T .bit else 1)

/-- Degree guarantees in the correction template.

The degree bound counts the extra bit factor unconditionally. The pad contributes `1`
to the scaled count but zero to the low count (`Letter.cost`). -/
structure Bounds (m k : ℕ) (e : Term B) : Prop where
  degree : e.slots.card + 1 + e.high + 1 ≤ 2 * k
  scaled : (e.slots.map Letter.scaled).sum + 1 = 2 * m * B
  cost : (e.slots.map Letter.cost).sum ≤ 2 * m * B - m

end Term

/-- The correction-template assertion.
An integral linear combination of terms with controlled count and weights,
realizing `Criterion` for all interpretations of the letters.
-/
def HasTemplate (B : ℕ) (a b : ℝ) (m k : ℕ) : Prop :=
  ∃ (s : Finset (Term B)) (c : Term B → ℤ),
    s.card ≤ (2 * k + 1) ^ (2 * B + 4) ∧
    (∀ e ∈ s, Term.Bounds m k e) ∧
    (∀ e, (c e).natAbs ≤ 2 ^ (12 * k)) ∧
    ∀ {R : Type*} [Ring R] (T : Letter B → Matrix C C R),
      Criterion t a b m k T (∑ e ∈ s, c e • e.eval t a b T)

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Window
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Clock_Window_Newton
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Quadratic convergence of the clock factorization algorithm

The key estimate on the factorization used for circuit construction: powers of two
degrees are correct after logarithmically many iterations. We also show that the
factorization equation holds in the limit. The only property of the projections used
here is that they sum to the identity and preserve degree. Slope control is proved
separately.
-/

section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Window

variable {R α : Type*} [Ring R]

namespace Series

/-- Vanishing through degree `n-1`. -/
def Vanishes (n : ℕ) (f : Series α R) : Prop :=
  ∀ s : Multiset α, s.card < n → coeff s f = 0

end Series

open Series

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Window
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Clock_Window_Slope
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Slope support

We first record that a grading on a ring induces a grading on its polarized series, given
weights on the colors. We use two such gradings on matrices of cells:

* Here: slope support (on either side of a given threshold), graded by a degree
  which is just the number of slots.
* Later, for the Pot credit calculation: add a second grading by credits.

We prove slope support of the two inverse factors (`fast` and `slow`) and also of the
actual factors, defined here (`fastFactor` and `slowFactor`).
-/

section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Window

open Series

variable {α R : Type*} [Ring R]

namespace Series

variable {ι : Type*} [AddCommMonoid ι]

/-- Given a grading of the coefficient ring and weights on the colors,
this says all the coefficients have grade equal to the total weight plus an offset. -/
def Graded (G : ι → AddSubgroup R) (w : Multiset α →+ ι) (d : ι) (f : Series α R) : Prop :=
  ∀ s, coeff s f ∈ G (w s + d)

end Series

variable {C : Type*}

local notation "Mat" => Matrix C C R
local notation "Ser" => Series α Mat

variable [Fintype C] [DecidableEq C]

/-- Slope support of a series. -/
abbrev OnSide (side : Side) (t : C → ℝ) (u : ℝ) (n : ℕ) (f : Ser) : Prop :=
  _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Window.Series.Graded (slope side t u) Multiset.cardHom n f

variable (t : C → ℝ) (u : ℝ) (T : α → Matrix C C R)

/-- Actual fast factor (inverse of `fast`). -/
def fastFactor : Ser := expo T * slow t u T

/-- Actual slow factor (inverse of `slow`). -/
def slowFactor : Ser := fast t u T * expo T

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Window
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Clock_Window_Cancellation
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Window cancellation

The cancellation theorem for a speed window, in an explicit form used to build a formula.

Here is the calculation in symbols. Write `E = F S` for the two-factor factorization of the
polarized exponential, at threshold `u`. Take the derivative for insertion of a slot at a
letter with matrix `L`. Assuming the letter matrices commute, we have

```
  F⁻¹ F' + S' S⁻¹ = F⁻¹ E' S⁻¹ = S L S⁻¹ = F⁻¹ L F.
```

The two summands have fast and slow slope support respectively, **counting** the extra slot.
Thus `X := F⁻¹ F'` is the fast projection of `S L S⁻¹`. The slow blocks of `L` make no
contribution because both `S` and `S⁻¹` have slow slope support. Now differentiate
`F_a W = F_b`, where `W` is the window on `[a,b)`:

```
  W' = W X_b - X_a W.
```

This expresses `W'` just using the blocks of `L` of displacement `≥ a`.
An analogous formula just uses the blocks of displacement `< b`.

This simplification of the cancellation argument has a further payoff. Since the fast
formula is *explicit* in the projected matrix of the marked slot, we can construct the
correction circuit already syntactically suitable for peeling; no need for a separate
cancellation argument there.
-/

section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Window

open Series

variable {C R α : Type*} [Fintype C] [DecidableEq C] [Ring R]

local notation "Mat" => Matrix C C R
local notation "Ser" => Series α Mat

variable (t : C → ℝ) (u a b : ℝ) (T : α → Matrix C C R)

/-- Fast projection term for slot insertion (also called `mark`). -/
def X : Mat →+ Ser where
  toFun L := cut .fast t u 1 (slowFactor t u T * const L * slow t u T)
  map_zero' := by simp
  map_add' _ _ := by simp [mul_add, add_mul]

/-- Slow projection term for slot insertion. -/
def Y : Mat →+ Ser where
  toFun L := cut .slow t u 1 (fast t u T * const L * fastFactor t u T)
  map_zero' := by simp
  map_add' _ _ := by simp [mul_add, add_mul]

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Window
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Clock_Window_Credit
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Path credits for window coefficients

A path grading (`Pot`) on matrices induces a grading on series. If each color's matrix
has the appropriate grade, all factors and windows are graded. Windows further enjoy
a special credit gain: to get credit from one slot it is enough to use only the blocks
of displacement `≥ a` (or alternatively only those of displacement `< b`).

Suppose a color `low` splits into `lo + mid + hi` as in `WindowTest`: the middle piece
gives one credit; each side piece gives `m` credits after one of the above projections.
If at least `m` slots of a window coefficient are low, the coefficient has full (`m`)
credit. Indeed, expand those slots by multilinearity. If some side piece occurs we
get full credit by the special credit gain. Otherwise we get one credit per mid.
-/

section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Window

open Series

variable {C R α : Type*} [Fintype C] [DecidableEq C] [Ring R]

local notation "Mat" => Matrix C C R
local notation "Ser" => Series α Mat

variable (t : C → ℝ) (u a b : ℝ)

section

variable {T : α → Matrix C C R}

/-! ## Changing alphabet -/

/-! ## Path credits -/

/-- The grading from a `Pot`, reindexed. -/
def pathGrade (p : Pot C R) (d : ℕ × ℕ) : AddSubgroup Mat := p.grade d.1 d.2

instance instGradedMonoidProdNatMatrixAddSubgroupPathGrade (p : Pot C R) : SetLike.GradedMonoid (pathGrade p) where
  one_mem := p.one_mem
  mul_mem := fun _ _ => p.mul_mem

/-- Series graded according to the score `c` for the slots
(and number of slots for the degree). -/
abbrev Scored (p : Pot C R) (c : Multiset α →+ ℕ) (d : ℕ × ℕ) (f : Ser) : Prop :=
  _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Window.Series.Graded (pathGrade p) (Multiset.cardHom.prod c) d f

end

/-! ## Application in a window test -/

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Window
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Clock_Window_Span
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Spanning by correction terms

Fix the parameters. We consider matrix expressions depending on a window test, i.e. a
matrix for every test. Our goal is an integral linear combination (with bounded coefficients)
of correction terms, representing the bit modulo a subgroup of errors (tagged + slow) for
every test. We work throughout with the predicate that such a representation exists. This
avoids any large explicit sums; it is easy to give bounds for the magnitudes of coefficients
during recursive expansions.

In this file we show that every fast coefficient of the relevant degrees is representable.
The bit identity will then complete the construction (`Template.lean`).
-/

section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Window

universe u v

open Series

/-- Parameters for the spanning proof. `d := 2 * m * B` slots will be assigned. -/
structure Problem (C : Type u) where
  t : C → ℝ
  a : ℝ
  b : ℝ
  ha : 0 < a
  hab : a ≤ b
  B : ℕ
  m : ℕ
  k : ℕ
  hm : 0 < m
  hk : 0 < k
  hk' : k = 2 * (2 * m * B)
  span (i j : C) : t i - t j < ((2 * m * B : ℕ) : ℝ) * b
  terms : Finset (Term B)
  mem_terms (e) : e ∈ terms ↔ Term.Bounds m k e

namespace Problem

variable {C : Type u} (q : Problem C)

/-- Number of slots to assign. -/
def d : ℕ := 2 * q.m * q.B

variable [Fintype C] [DecidableEq C]

/-- One window test for this problem, including the coefficient ring. -/
structure Test where
  R : Type v
  [ring : Ring R]
  T : Letter q.B → Matrix C C R
  p : Pot C R
  data : WindowTest q.t q.a q.b q.m T p

attribute [instance] Test.ring

/-- A matrix for each test. -/
abbrev Family := (x : q.Test) → Matrix C C x.R

/-- The error subgroup consists of matrices with full credit, plus matrices of slow
displacement (both of bounded degree). -/
def err (x : q.Test) : AddSubgroup (Matrix C C x.R) :=
  x.p.grade (2 * q.k) q.m ⊔
    (x.p.grade (2 * q.k) 0 ⊓ slope .slow q.t q.a (2 * q.k))

/-- A family has a representation by correction terms at a given log cost. -/
def Good (n : ℕ) (f : q.Family) : Prop :=
  ∃ c : Term q.B → ℤ, (∀ e, (c e).natAbs ≤ 2 ^ n) ∧
    ∀ x, f x - ∑ e ∈ q.terms, c e • e.eval q.t q.a q.b x.T ∈ q.err x

variable {q}
variable {f g : q.Family} {n : ℕ}

/-! ## Slot assignments -/

variable (q)

/-- Optional extra bit. -/
def tailBit (extra : Bool) : q.Family :=
  fun x => if extra then x.T .bit else 1

/-! ## Representability of the fast coefficients -/

end Problem

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Window
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Comparison_Aperture
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.instCoeFunForallPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Aperture for reading digits

Definitions from "Precision and the read profile". Write the slopes
conditions without division.
-/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open OAI.NumberTheory.Transcendence.Tensor (Plane)
open MeasureTheory

/-- Aperture mass Δ. -/
def apertureMass : ℝ := ∫ P in aperture, P 0 ∂angular

end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Comparison_CoreTest
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.instCoeFunForallPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.instFiniteSpace _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Core of a tag test

We pair a virtual spectral algebra with reduction and a map from the
algebra of label functions. Reduction here can incorporate applying
a field automorphism (e.g. inverse Frobenius of the chosen place), so
there's a single ring map to apply before using the algebra.
-/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis
open NumberField

open OAI.NumberTheory.Transcendence.Tensor (Plane)

namespace CoreTest

variable {K k : Type} [Field K] [NumberField K] [Field k] {m : ℕ}
variable {A : SpectralAlgebra k m} {E : Type} (t : CoreTest K A E)

variable {F : Type}

variable {t : CoreTest K A E} {V : View Plane E}

/-- Apply availability to an integral signal. -/
lemma Available.pass (h : t.Available V) {u : Plane} {x : E → 𝓞 K}
    (hx : V.center.Holds u x)
    {P : Momentum} (hP : ((3 / 4 : ℝ) : EReal) < P.coord u) :
    A.Pass m (t.eval x) P :=
  h (hx.map t.red) hP

end CoreTest
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_DigitSum_Estimates
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Scalar estimates for accumulating digits

We use the manuscript's precision level at *each* index independently.
We don't need the additional reduction to just three circuits.
The tail is controlled directly: any polynomial in `log(k+log m)`
at depth `k = N - j ≥ 1` from the end
is absorbed by `c k + (log m)^(1/4)`, even leaving room for inexpensive
summation. We allow a bounded cumulative expenditure, charging both price
errors and log-width errors against the same `1/k^2` schedule.

`D` denotes the uniform digit size/error constant in `HasDigitCircuits`
(not a site). `Fits` says the width bounds can cover both initialization
and each step.

Asymptotic estimates here use the `scl` tactic from OAI.NumberTheory.Transcendence.
-/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum

open Primes Real Filter

variable {sa : ScaleParams}

variable {K : Type} [Field K] [NumberField K]
variable (Q : DigitPrime K)

/-- Log width of output `y`. -/
def outputWidth (m : ℕ) : ℝ :=
  ((m : ℝ) + extra m) * Q.c + 2 * Q.C + log 2

@[reducible] noncomputable def ec81416_4772_1_0 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18014261070790660) (nat_lit 1)

@[reducible] noncomputable def ec81416_4772_1_1 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 725353647094370133934082800) (nat_lit 1)

@[reducible] noncomputable def ec81416_4772_1_2 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18014261066334208) (nat_lit 1)

@[reducible] noncomputable def ec81416_4772_1_5 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 549756076036) (nat_lit 1)

@[reducible] noncomputable def ec81416_4772_1_7 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83888720) (nat_lit 1)

@[reducible] noncomputable def ec81416_4772_1_10 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 483570327845851669908686800) (nat_lit 1)

@[reducible] noncomputable def ec81416_4772_1_14 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18014261066334216) (nat_lit 1)

@[reducible] noncomputable def ec81416_4772_1_15 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) (nat_lit 1)

@[reducible] noncomputable def ec81416_4772_1_16 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 549751619596) (nat_lit 1)

@[reducible] noncomputable def ec81416_4772_1_17 :
    Real → Real :=
  fun (c : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false c

@[reducible] noncomputable def ec81416_4772_1_24 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) (nat_lit 1)

@[reducible] noncomputable def ec81416_4772_1_25 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 498460498416925526939744929155514372) (nat_lit 1)

@[reducible] noncomputable def ec81416_4772_1_26 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12582916) (nat_lit 1)

@[reducible] noncomputable def ec81416_4772_1_29 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 483570327845851669908686800) ec81416_4772_1_10

@[reducible] noncomputable def ec81416_4772_1_30 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 498460498416925526939744929155514372) ec81416_4772_1_25

@[reducible] noncomputable def ec81416_4772_1_32 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 549756076036) ec81416_4772_1_5

@[reducible] noncomputable def ec81416_4772_1_35 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) ec81416_4772_1_15

@[reducible] noncomputable def ec81416_4772_1_36 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83888720) ec81416_4772_1_7

@[reducible] noncomputable def ec81416_4772_1_37 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18014261070790660) ec81416_4772_1_0

@[reducible] noncomputable def ec81416_4772_1_38 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) ec81416_4772_1_24

@[reducible] noncomputable def ec81416_4772_1_40 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18014261066334216) ec81416_4772_1_14

@[reducible] noncomputable def ec81416_4772_1_41 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 725353647094370133934082800) ec81416_4772_1_1

@[reducible] noncomputable def ec81416_4772_1_42 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12582916) ec81416_4772_1_26

@[reducible] noncomputable def ec81416_4772_1_43 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18014261066334208) ec81416_4772_1_2

@[reducible] noncomputable def ec81416_4772_1_44 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 549751619596) ec81416_4772_1_16

@[reducible] noncomputable def ec81416_4772_1_45 :
    Real → Real :=
  fun (c : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) (ec81416_4772_1_17 c)

@[reducible] noncomputable def ec81416_4772_1_54 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 498460498416925526939744929155514372) ec81416_4772_1_30

@[reducible] noncomputable def ec81416_4772_1_57 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 549751619596) ec81416_4772_1_44

@[reducible] noncomputable def ec81416_4772_1_58 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83888720) ec81416_4772_1_36

@[reducible] noncomputable def ec81416_4772_1_59 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 483570327845851669908686800) ec81416_4772_1_29

@[reducible] noncomputable def ec81416_4772_1_60 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 549756076036) ec81416_4772_1_32

@[reducible] noncomputable def ec81416_4772_1_61 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12582916) ec81416_4772_1_42

@[reducible] noncomputable def ec81416_4772_1_62 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 725353647094370133934082800) ec81416_4772_1_41

@[reducible] noncomputable def ec81416_4772_1_64 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18014261070790660) ec81416_4772_1_37

@[reducible] noncomputable def ec81416_4772_1_67 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18014261066334216) ec81416_4772_1_40

@[reducible] noncomputable def ec81416_4772_1_74 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 483570327845851669908686800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 483570327845851669908686800) (nat_lit 1)) :=
  fun (c : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 483570327845851669908686800) (nat_lit 1) (ec81416_4772_1_17 c) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 483570327845851669908686800))

@[reducible] noncomputable def ec81416_4772_1_89 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec81416_4772_1_52

@[reducible] noncomputable def ec81416_4772_1_103 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 498460498416925526939744929155514372) ec81416_4772_1_54

@[reducible] noncomputable def ec81416_4772_1_108 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83888720) ec81416_4772_1_58

@[reducible] noncomputable def ec81416_4772_1_109 :
    Real → Real → Real :=
  fun (c C : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelope (ec81416_4772_1_45 c) (ec81416_4772_1_20 C)

@[reducible] noncomputable def ec81416_4772_1_111 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 725353647094370133934082800) ec81416_4772_1_62

@[reducible] noncomputable def ec81416_4772_1_114 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 483570327845851669908686800) ec81416_4772_1_59

@[reducible] noncomputable def ec81416_4772_1_127 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 498460498416925526939744929155514372) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 498460498416925526939744929155514372) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 498460498416925526939744929155514372) (nat_lit 1) ec81416_4772_1_52 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 498460498416925526939744929155514372))

@[reducible] noncomputable def ec81416_4772_1_128 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 498460498416925526939744929155514372) ec81416_4772_1_103

@[reducible] noncomputable def ec81416_4772_1_130 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18014261070790660) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18014261070790660) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18014261070790660) (nat_lit 1) ec81416_4772_1_52 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 18014261070790660))

@[reducible] noncomputable def ec81416_4772_1_132 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 725353647094370133934082800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 725353647094370133934082800) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 725353647094370133934082800) (nat_lit 1) ec81416_4772_1_52 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 725353647094370133934082800))

@[reducible] noncomputable def ec81416_4772_1_134 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83888720) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83888720) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 83888720) (nat_lit 1) ec81416_4772_1_52 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 83888720))

@[reducible] noncomputable def ec81416_4772_1_135 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12582916) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12582916) (nat_lit 1) ec81416_4772_1_52 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12582916))

@[reducible] noncomputable def ec81416_4772_1_137 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 549751619596) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 549751619596) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 549751619596) (nat_lit 1) ec81416_4772_1_52 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 549751619596))

@[reducible] noncomputable def ec81416_4772_1_140 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4194308) (nat_lit 1) ec81416_4772_1_52 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4194308))

@[reducible] noncomputable def ec81416_4772_1_142 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 483570327845851669908686800) ec81416_4772_1_114

@[reducible] noncomputable def ec81416_4772_1_146 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18014261066334208) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18014261066334208) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18014261066334208) (nat_lit 1) ec81416_4772_1_52 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 18014261066334208))

@[reducible] noncomputable def ec81416_4772_1_150 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) (nat_lit 1) ec81416_4772_1_52 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680))

@[reducible] noncomputable def ec81416_4772_1_151 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 549756076036) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 549756076036) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 549756076036) (nat_lit 1) ec81416_4772_1_52 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 549756076036))

@[reducible] noncomputable def ec81416_4772_1_153 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18014261066334216) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18014261066334216) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18014261066334216) (nat_lit 1) ec81416_4772_1_52 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 18014261066334216))

@[reducible] noncomputable def ec81416_4772_1_154 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 725353647094370133934082800) ec81416_4772_1_111

@[reducible] noncomputable def ec81416_4772_1_164 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 498460498416925526939744929155514372) ec81416_4772_1_128

@[reducible] noncomputable def ec81416_4772_1_166 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 725353647094370133934082800) ec81416_4772_1_154

@[reducible] noncomputable def ec81416_4772_1_171 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 483570327845851669908686800) ec81416_4772_1_142

@[reducible] noncomputable def ec81416_4772_1_181 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 483570327845851669908686800) ec81416_4772_1_171

@[reducible] noncomputable def ec81416_4772_1_183 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 725353647094370133934082800) ec81416_4772_1_166

@[reducible] noncomputable def ec81416_4772_1_185 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 498460498416925526939744929155514372) ec81416_4772_1_164

@[reducible] noncomputable def ec81416_4772_1_190 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 483570327845851669908686800) ec81416_4772_1_181

@[reducible] noncomputable def ec81416_4772_1_191 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 725353647094370133934082800) ec81416_4772_1_183

@[reducible] noncomputable def ec81416_4772_1_192 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 498460498416925526939744929155514372) ec81416_4772_1_185

@[reducible] noncomputable def ec81416_4772_1_195 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 483570327845851669908686800) ec81416_4772_1_190

@[reducible] noncomputable def ec81416_4772_1_196 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 483570327845851669908686800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 483570327845851669908686800) ec81416_4772_1_10) :=
  fun (c : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 483570327845851669908686800) ec81416_4772_1_10 ec81416_4772_1_52 (ec81416_4772_1_74 c)

@[reducible] noncomputable def ec81416_4772_1_197 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 725353647094370133934082800) ec81416_4772_1_191

@[reducible] noncomputable def ec81416_4772_1_199 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 498460498416925526939744929155514372) ec81416_4772_1_192

@[reducible] noncomputable def ec81416_4772_1_201 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec81416_4772_1_198

@[reducible] noncomputable def ec81416_4772_1_203 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 483570327845851669908686800) ec81416_4772_1_195

@[reducible] noncomputable def ec81416_4772_1_204 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 725353647094370133934082800) ec81416_4772_1_197

@[reducible] noncomputable def ec81416_4772_1_205 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 498460498416925526939744929155514372) ec81416_4772_1_199

@[reducible] noncomputable def ec81416_4772_1_211 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 725353647094370133934082800) ec81416_4772_1_204

@[reducible] noncomputable def ec81416_4772_1_220 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 498460498416925526939744929155514372) ec81416_4772_1_205

@[reducible] noncomputable def ec81416_4772_1_221 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83888720) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83888720) ec81416_4772_1_7) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 83888720) ec81416_4772_1_7 ec81416_4772_1_89 ec81416_4772_1_134

@[reducible] noncomputable def ec81416_4772_1_226 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 725353647094370133934082800) ec81416_4772_1_211

@[reducible] noncomputable def ec81416_4772_1_228 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 498460498416925526939744929155514372) ec81416_4772_1_220

@[reducible] noncomputable def ec81416_4772_1_230 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 725353647094370133934082800) ec81416_4772_1_226

@[reducible] noncomputable def ec81416_4772_1_233 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 498460498416925526939744929155514372) ec81416_4772_1_228

@[reducible] noncomputable def ec81416_4772_1_242 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 498460498416925526939744929155514372) ec81416_4772_1_233

@[reducible] noncomputable def ec81416_4772_1_247 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 725353647094370133934082800) ec81416_4772_1_230

@[reducible] noncomputable def ec81416_4772_1_254 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 498460498416925526939744929155514372) ec81416_4772_1_242

@[reducible] noncomputable def ec81416_4772_1_255 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 725353647094370133934082800) ec81416_4772_1_247

@[reducible] noncomputable def ec81416_4772_1_257 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 725353647094370133934082800) ec81416_4772_1_255

@[reducible] noncomputable def ec81416_4772_1_259 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 498460498416925526939744929155514372) ec81416_4772_1_254

@[reducible] noncomputable def ec81416_4772_1_268 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 725353647094370133934082800) ec81416_4772_1_257

@[reducible] noncomputable def ec81416_4772_1_271 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12582916) ec81416_4772_1_26) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12582916) ec81416_4772_1_26 ec81416_4772_1_198 ec81416_4772_1_135

@[reducible] noncomputable def ec81416_4772_1_283 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) ec81416_4772_1_24) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) ec81416_4772_1_24 ec81416_4772_1_201 ec81416_4772_1_150

@[reducible] noncomputable def ec81416_4772_1_300 :
    Real → Real → Real :=
  fun (c C : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelope ec81416_4772_1_249 (ec81416_4772_1_109 c C)

@[reducible] noncomputable def ec81416_4772_1_329 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec81416_4772_1_38 ec81416_4772_1_283

@[reducible] noncomputable def ec81416_4772_1_340 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 483570327845851669908686800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 483570327845851669908686800) ec81416_4772_1_29) :=
  fun (c : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 483570327845851669908686800) ec81416_4772_1_29 ec81416_4772_1_201 (ec81416_4772_1_196 c)

@[reducible] noncomputable def ec81416_4772_1_352 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83888720) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83888720) ec81416_4772_1_36) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 83888720) ec81416_4772_1_36 ec81416_4772_1_201 ec81416_4772_1_221

@[reducible] noncomputable def ec81416_4772_1_366 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) ec81416_4772_1_15) :=
  fun (c C : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4194308) ec81416_4772_1_15 (ec81416_4772_1_300 c C) ec81416_4772_1_140

@[reducible] noncomputable def ec81416_4772_1_390 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (c C : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4194308) ec81416_4772_1_35 (ec81416_4772_1_366 c C)

@[reducible] noncomputable def ec81416_4772_1_408 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12582916) ec81416_4772_1_42) :=
  fun (c C : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12582916) ec81416_4772_1_42 (ec81416_4772_1_300 c C) ec81416_4772_1_271

@[reducible] noncomputable def ec81416_4772_1_421 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (c C : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12582916) ec81416_4772_1_61 (ec81416_4772_1_408 c C)

@[reducible] noncomputable def ec81416_4772_1_540 :
    Real → Real :=
  fun (i : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false i

@[reducible] noncomputable def ec81416_4772_1_541 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (c C : Real) ↦ ec81416_4772_1_421 c C

@[reducible] noncomputable def ec81416_4772_1_546 :
    Real → Real → Real :=
  fun (c C : Real) ↦ ec81416_4772_1_300 c C

@[reducible] noncomputable def ec81416_4772_1_559 :
    Nat → Real :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec81416_4772_1_19 m)

@[reducible] noncomputable def ec81416_4772_1_564 :
    Real → Real :=
  fun (i : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec81416_4772_1_555 i)

@[reducible] noncomputable def ec81416_4772_1_567 :
    Real → Real :=
  fun (i : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec81416_4772_1_540 i)

@[reducible] noncomputable def ec81416_4772_1_570 :
    Nat → Real :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec81416_4772_1_559 m)

@[reducible] noncomputable def ec81416_4772_1_574 :
    Real → Nat → Real :=
  fun (c : Real) (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec81416_4772_1_556 c m)

@[reducible] noncomputable def ec81416_4772_1_575 :
    Nat → Real :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec81416_4772_1_561 m)

@[reducible] noncomputable def ec81416_4772_1_578 :
    Real → Real :=
  fun (i : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec81416_4772_1_567 i)

@[reducible] noncomputable def ec81416_4772_1_580 :
    Nat → Real :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec81416_4772_1_572 m)

@[reducible] noncomputable def ec81416_4772_1_581 :
    Real → Nat → Real :=
  fun (i : Real) (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec81416_4772_1_571 i m)

@[reducible] noncomputable def ec81416_4772_1_586 :
    Real → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 498460498416925526939744929155514372) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 498460498416925526939744929155514372) ec81416_4772_1_25) :=
  fun (c : Real) (m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 498460498416925526939744929155514372) ec81416_4772_1_25 (ec81416_4772_1_556 c m) ec81416_4772_1_127

@[reducible] noncomputable def ec81416_4772_1_587 :
    Nat → Real :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec81416_4772_1_573 m)

@[reducible] noncomputable def ec81416_4772_1_590 :
    Real → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 483570327845851669908686800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 483570327845851669908686800) ec81416_4772_1_59) :=
  fun (c : Real) (m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 483570327845851669908686800) ec81416_4772_1_59 (ec81416_4772_1_559 m) (ec81416_4772_1_340 c)

@[reducible] noncomputable def ec81416_4772_1_591 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 549756076036) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 549756076036) ec81416_4772_1_5) :=
  fun (i : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 549756076036) ec81416_4772_1_5 (ec81416_4772_1_567 i) ec81416_4772_1_151

@[reducible] noncomputable def ec81416_4772_1_594 :
    Nat → Real :=
  fun (m : Nat) ↦ ec81416_4772_1_68 ec81416_4772_1_262 (ec81416_4772_1_575 m)

@[reducible] noncomputable def ec81416_4772_1_596 :
    Real → Real → Nat → Real :=
  fun (c i : Real) (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec81416_4772_1_582 c i m)

@[reducible] noncomputable def ec81416_4772_1_598 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18014261066334216) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18014261066334216) ec81416_4772_1_14) :=
  fun (m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18014261066334216) ec81416_4772_1_14 (ec81416_4772_1_572 m) ec81416_4772_1_153

@[reducible] noncomputable def ec81416_4772_1_601 :
    Real → Nat → Real :=
  fun (c : Real) (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec81416_4772_1_584 c m)

@[reducible] noncomputable def ec81416_4772_1_603 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18014261066334208) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18014261066334208) ec81416_4772_1_2) :=
  fun (m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18014261066334208) ec81416_4772_1_2 (ec81416_4772_1_572 m) ec81416_4772_1_146

@[reducible] noncomputable def ec81416_4772_1_606 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 549751619596) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 549751619596) ec81416_4772_1_16) :=
  fun (m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 549751619596) ec81416_4772_1_16 (ec81416_4772_1_575 m) ec81416_4772_1_137

@[reducible] noncomputable def ec81416_4772_1_608 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 725353647094370133934082800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 725353647094370133934082800) ec81416_4772_1_1) :=
  fun (m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 725353647094370133934082800) ec81416_4772_1_1 (ec81416_4772_1_575 m) ec81416_4772_1_132

@[reducible] noncomputable def ec81416_4772_1_609 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83888720) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83888720) ec81416_4772_1_58) :=
  fun (i : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 83888720) ec81416_4772_1_58 (ec81416_4772_1_578 i) ec81416_4772_1_352

@[reducible] noncomputable def ec81416_4772_1_613 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18014261066334208) ec81416_4772_1_43 (ec81416_4772_1_603 m)

@[reducible] noncomputable def ec81416_4772_1_625 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (i : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 83888720) ec81416_4772_1_108 (ec81416_4772_1_609 i)

@[reducible] noncomputable def ec81416_4772_1_629 :
    Real → Real → Nat → Real :=
  fun (c C : Real) (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec81416_4772_1_615 c C m)

@[reducible] noncomputable def ec81416_4772_1_632 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 725353647094370133934082800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 725353647094370133934082800) ec81416_4772_1_41) :=
  fun (m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 725353647094370133934082800) ec81416_4772_1_41 ec81416_4772_1_201 (ec81416_4772_1_608 m)

@[reducible] noncomputable def ec81416_4772_1_636 :
    Nat → Real :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec81416_4772_1_621 m)

@[reducible] noncomputable def ec81416_4772_1_637 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18014261066334216) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18014261066334216) ec81416_4772_1_40) :=
  fun (m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18014261066334216) ec81416_4772_1_40 (ec81416_4772_1_557 m) (ec81416_4772_1_598 m)

@[reducible] noncomputable def ec81416_4772_1_638 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18014261070790660) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18014261070790660) ec81416_4772_1_0) :=
  fun (m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18014261070790660) ec81416_4772_1_0 (ec81416_4772_1_621 m) ec81416_4772_1_130

@[reducible] noncomputable def ec81416_4772_1_639 :
    Real → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 483570327845851669908686800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 483570327845851669908686800) ec81416_4772_1_114) :=
  fun (c : Real) (m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 483570327845851669908686800) ec81416_4772_1_114 (ec81416_4772_1_574 c m) (ec81416_4772_1_590 c m)

@[reducible] noncomputable def ec81416_4772_1_641 :
    Real → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 498460498416925526939744929155514372) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 498460498416925526939744929155514372) ec81416_4772_1_30) :=
  fun (c : Real) (m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 498460498416925526939744929155514372) ec81416_4772_1_30 (ec81416_4772_1_584 c m) (ec81416_4772_1_586 c m)

@[reducible] noncomputable def ec81416_4772_1_642 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 549756076036) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 549756076036) ec81416_4772_1_32) :=
  fun (i : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 549756076036) ec81416_4772_1_32 (ec81416_4772_1_578 i) (ec81416_4772_1_591 i)

@[reducible] noncomputable def ec81416_4772_1_644 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18014261066334216) ec81416_4772_1_67 (ec81416_4772_1_637 m)

@[reducible] noncomputable def ec81416_4772_1_651 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (i : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 549756076036) ec81416_4772_1_60 (ec81416_4772_1_642 i)

@[reducible] noncomputable def ec81416_4772_1_654 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 549751619596) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 549751619596) ec81416_4772_1_44) :=
  fun (m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 549751619596) ec81416_4772_1_44 (ec81416_4772_1_594 m) (ec81416_4772_1_606 m)

@[reducible] noncomputable def ec81416_4772_1_660 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 549751619596) ec81416_4772_1_57 (ec81416_4772_1_654 m)

@[reducible] noncomputable def ec81416_4772_1_661 :
    Real → Real → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 483570327845851669908686800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 483570327845851669908686800) ec81416_4772_1_142) :=
  fun (c i : Real) (m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 483570327845851669908686800) ec81416_4772_1_142 (ec81416_4772_1_564 i) (ec81416_4772_1_639 c m)

@[reducible] noncomputable def ec81416_4772_1_667 :
    Real → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 725353647094370133934082800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 725353647094370133934082800) ec81416_4772_1_62) :=
  fun (c : Real) (m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 725353647094370133934082800) ec81416_4772_1_62 (ec81416_4772_1_601 c m) (ec81416_4772_1_632 m)

@[reducible] noncomputable def ec81416_4772_1_670 :
    Real → Real → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 483570327845851669908686800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 483570327845851669908686800) ec81416_4772_1_171) :=
  fun (c i : Real) (m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 483570327845851669908686800) ec81416_4772_1_171 (ec81416_4772_1_540 i) (ec81416_4772_1_661 c i m)

@[reducible] noncomputable def ec81416_4772_1_673 :
    Real → Real → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 498460498416925526939744929155514372) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 498460498416925526939744929155514372) ec81416_4772_1_54) :=
  fun (c C : Real) (m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 498460498416925526939744929155514372) ec81416_4772_1_54 (ec81416_4772_1_629 c C m) (ec81416_4772_1_641 c m)

@[reducible] noncomputable def ec81416_4772_1_675 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18014261070790660) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18014261070790660) ec81416_4772_1_37) :=
  fun (m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18014261070790660) ec81416_4772_1_37 (ec81416_4772_1_636 m) (ec81416_4772_1_638 m)

@[reducible] noncomputable def ec81416_4772_1_677 :
    Real → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 725353647094370133934082800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 725353647094370133934082800) ec81416_4772_1_111) :=
  fun (c : Real) (m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 725353647094370133934082800) ec81416_4772_1_111 (ec81416_4772_1_580 m) (ec81416_4772_1_667 c m)

@[reducible] noncomputable def ec81416_4772_1_678 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18014261070790660) ec81416_4772_1_64 (ec81416_4772_1_675 m)

@[reducible] noncomputable def ec81416_4772_1_682 :
    Real → Real → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 483570327845851669908686800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 483570327845851669908686800) ec81416_4772_1_181) :=
  fun (c i : Real) (m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 483570327845851669908686800) ec81416_4772_1_181 (ec81416_4772_1_567 i) (ec81416_4772_1_670 c i m)

@[reducible] noncomputable def ec81416_4772_1_690 :
    Real → Real → Real → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 498460498416925526939744929155514372) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 498460498416925526939744929155514372) ec81416_4772_1_103) :=
  fun (c C i : Real) (m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 498460498416925526939744929155514372) ec81416_4772_1_103 (ec81416_4772_1_582 c i m) (ec81416_4772_1_673 c C m)

@[reducible] noncomputable def ec81416_4772_1_691 :
    Real → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 725353647094370133934082800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 725353647094370133934082800) ec81416_4772_1_154) :=
  fun (c : Real) (m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 725353647094370133934082800) ec81416_4772_1_154 (ec81416_4772_1_570 m) (ec81416_4772_1_677 c m)

@[reducible] noncomputable def ec81416_4772_1_694 :
    Real → Real → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 483570327845851669908686800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 483570327845851669908686800) ec81416_4772_1_190) :=
  fun (c i : Real) (m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 483570327845851669908686800) ec81416_4772_1_190 (ec81416_4772_1_596 c i m) (ec81416_4772_1_682 c i m)

@[reducible] noncomputable def ec81416_4772_1_697 :
    Real → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 725353647094370133934082800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 725353647094370133934082800) ec81416_4772_1_166) :=
  fun (c : Real) (m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 725353647094370133934082800) ec81416_4772_1_166 (ec81416_4772_1_587 m) (ec81416_4772_1_691 c m)

@[reducible] noncomputable def ec81416_4772_1_699 :
    Real → Real → Real → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 498460498416925526939744929155514372) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 498460498416925526939744929155514372) ec81416_4772_1_128) :=
  fun (c C i : Real) (m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 498460498416925526939744929155514372) ec81416_4772_1_128 (ec81416_4772_1_615 c C m) (ec81416_4772_1_690 c C i m)

@[reducible] noncomputable def ec81416_4772_1_700 :
    Real → Real → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 483570327845851669908686800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 483570327845851669908686800) ec81416_4772_1_195) :=
  fun (c i : Real) (m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 483570327845851669908686800) ec81416_4772_1_195 (ec81416_4772_1_581 i m) (ec81416_4772_1_694 c i m)

@[reducible] noncomputable def ec81416_4772_1_701 :
    Real → Real → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 725353647094370133934082800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 725353647094370133934082800) ec81416_4772_1_183) :=
  fun (c i : Real) (m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 725353647094370133934082800) ec81416_4772_1_183 (ec81416_4772_1_540 i) (ec81416_4772_1_697 c m)

@[reducible] noncomputable def ec81416_4772_1_703 :
    Real → Real → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (c i : Real) (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 483570327845851669908686800) ec81416_4772_1_203 (ec81416_4772_1_700 c i m)

@[reducible] noncomputable def ec81416_4772_1_716 :
    Real → Real → Real → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 498460498416925526939744929155514372) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 498460498416925526939744929155514372) ec81416_4772_1_164) :=
  fun (c C i : Real) (m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 498460498416925526939744929155514372) ec81416_4772_1_164 (ec81416_4772_1_546 c C) (ec81416_4772_1_699 c C i m)

@[reducible] noncomputable def ec81416_4772_1_718 :
    Real → Real → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 725353647094370133934082800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 725353647094370133934082800) ec81416_4772_1_191) :=
  fun (c i : Real) (m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 725353647094370133934082800) ec81416_4772_1_191 (ec81416_4772_1_567 i) (ec81416_4772_1_701 c i m)

@[reducible] noncomputable def ec81416_4772_1_720 :
    Real → Real → Real → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 498460498416925526939744929155514372) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 498460498416925526939744929155514372) ec81416_4772_1_185) :=
  fun (c C i : Real) (m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 498460498416925526939744929155514372) ec81416_4772_1_185 (ec81416_4772_1_540 i) (ec81416_4772_1_716 c C i m)

@[reducible] noncomputable def ec81416_4772_1_723 :
    Real → Real → Real → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 498460498416925526939744929155514372) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 498460498416925526939744929155514372) ec81416_4772_1_192) :=
  fun (c C i : Real) (m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 498460498416925526939744929155514372) ec81416_4772_1_192 (ec81416_4772_1_567 i) (ec81416_4772_1_720 c C i m)

@[reducible] noncomputable def ec81416_4772_1_724 :
    Real → Real → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 725353647094370133934082800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 725353647094370133934082800) ec81416_4772_1_197) :=
  fun (c i : Real) (m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 725353647094370133934082800) ec81416_4772_1_197 (ec81416_4772_1_596 c i m) (ec81416_4772_1_718 c i m)

@[reducible] noncomputable def ec81416_4772_1_731 :
    Real → Real → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 725353647094370133934082800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 725353647094370133934082800) ec81416_4772_1_204) :=
  fun (c i : Real) (m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 725353647094370133934082800) ec81416_4772_1_204 (ec81416_4772_1_581 i m) (ec81416_4772_1_724 c i m)

@[reducible] noncomputable def ec81416_4772_1_732 :
    Real → Real → Real → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 498460498416925526939744929155514372) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 498460498416925526939744929155514372) ec81416_4772_1_199) :=
  fun (c C i : Real) (m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 498460498416925526939744929155514372) ec81416_4772_1_199 (ec81416_4772_1_596 c i m) (ec81416_4772_1_723 c C i m)

@[reducible] noncomputable def ec81416_4772_1_734 :
    Real → Real → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 725353647094370133934082800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 725353647094370133934082800) ec81416_4772_1_211) :=
  fun (c i : Real) (m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 725353647094370133934082800) ec81416_4772_1_211 (ec81416_4772_1_17 c) (ec81416_4772_1_731 c i m)

@[reducible] noncomputable def ec81416_4772_1_736 :
    Real → Real → Real → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 498460498416925526939744929155514372) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 498460498416925526939744929155514372) ec81416_4772_1_205) :=
  fun (c C i : Real) (m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 498460498416925526939744929155514372) ec81416_4772_1_205 (ec81416_4772_1_581 i m) (ec81416_4772_1_732 c C i m)

@[reducible] noncomputable def ec81416_4772_1_739 :
    Real → Real → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 725353647094370133934082800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 725353647094370133934082800) ec81416_4772_1_226) :=
  fun (c i : Real) (m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 725353647094370133934082800) ec81416_4772_1_226 (ec81416_4772_1_559 m) (ec81416_4772_1_734 c i m)

@[reducible] noncomputable def ec81416_4772_1_740 :
    Real → Real → Real → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 498460498416925526939744929155514372) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 498460498416925526939744929155514372) ec81416_4772_1_220) :=
  fun (c C i : Real) (m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 498460498416925526939744929155514372) ec81416_4772_1_220 (ec81416_4772_1_17 c) (ec81416_4772_1_736 c C i m)

@[reducible] noncomputable def ec81416_4772_1_743 :
    Real → Real → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 725353647094370133934082800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 725353647094370133934082800) ec81416_4772_1_230) :=
  fun (c i : Real) (m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 725353647094370133934082800) ec81416_4772_1_230 (ec81416_4772_1_564 i) (ec81416_4772_1_739 c i m)

@[reducible] noncomputable def ec81416_4772_1_744 :
    Real → Real → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 725353647094370133934082800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 725353647094370133934082800) ec81416_4772_1_247) :=
  fun (c i : Real) (m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 725353647094370133934082800) ec81416_4772_1_247 (ec81416_4772_1_561 m) (ec81416_4772_1_743 c i m)

@[reducible] noncomputable def ec81416_4772_1_745 :
    Real → Real → Real → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 498460498416925526939744929155514372) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 498460498416925526939744929155514372) ec81416_4772_1_228) :=
  fun (c C i : Real) (m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 498460498416925526939744929155514372) ec81416_4772_1_228 (ec81416_4772_1_611 c m) (ec81416_4772_1_740 c C i m)

@[reducible] noncomputable def ec81416_4772_1_746 :
    Real → Real → Real → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 498460498416925526939744929155514372) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 498460498416925526939744929155514372) ec81416_4772_1_233) :=
  fun (c C i : Real) (m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 498460498416925526939744929155514372) ec81416_4772_1_233 C (ec81416_4772_1_745 c C i m)

@[reducible] noncomputable def ec81416_4772_1_747 :
    Real → Real → Real → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 498460498416925526939744929155514372) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 498460498416925526939744929155514372) ec81416_4772_1_242) :=
  fun (c C i : Real) (m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 498460498416925526939744929155514372) ec81416_4772_1_242 (ec81416_4772_1_559 m) (ec81416_4772_1_746 c C i m)

@[reducible] noncomputable def ec81416_4772_1_748 :
    Real → Real → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 725353647094370133934082800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 725353647094370133934082800) ec81416_4772_1_255) :=
  fun (c i : Real) (m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 725353647094370133934082800) ec81416_4772_1_255 (ec81416_4772_1_636 m) (ec81416_4772_1_744 c i m)

@[reducible] noncomputable def ec81416_4772_1_749 :
    Real → Real → Real → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 498460498416925526939744929155514372) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 498460498416925526939744929155514372) ec81416_4772_1_254) :=
  fun (c C i : Real) (m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 498460498416925526939744929155514372) ec81416_4772_1_254 (ec81416_4772_1_564 i) (ec81416_4772_1_747 c C i m)

@[reducible] noncomputable def ec81416_4772_1_750 :
    Real → Real → Real → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (c C i : Real) (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 498460498416925526939744929155514372) ec81416_4772_1_259 (ec81416_4772_1_749 c C i m)

@[reducible] noncomputable def ec81416_4772_1_764 :
    Real → Real → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 725353647094370133934082800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 725353647094370133934082800) ec81416_4772_1_257) :=
  fun (c i : Real) (m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 725353647094370133934082800) ec81416_4772_1_257 (ec81416_4772_1_594 m) (ec81416_4772_1_748 c i m)

@[reducible] noncomputable def ec81416_4772_1_766 :
    Real → Real → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (c i : Real) (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 725353647094370133934082800) ec81416_4772_1_268 (ec81416_4772_1_764 c i m)

@[reducible] noncomputable def ec81416_4772_1_892 :
    Real → Real → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (c i : Real) (m : Nat) ↦ ec81416_4772_1_703 c i m

@[reducible] noncomputable def ec81416_4995_1_3 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 329849196485456) (nat_lit 1)

@[reducible] noncomputable def ec81416_4995_1_7 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83886280) (nat_lit 1)

@[reducible] noncomputable def ec81416_4995_1_11 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83886200) (nat_lit 1)

@[reducible] noncomputable def ec81416_4995_1_12 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)

@[reducible] noncomputable def ec81416_4995_1_14 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 46468086191437308910507520) (nat_lit 1)

@[reducible] noncomputable def ec81416_4995_1_16 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2535301200161310898501254644004) (nat_lit 1)

@[reducible] noncomputable def ec81416_4995_1_17 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7378697629483820652800) (nat_lit 1)

@[reducible] noncomputable def ec81416_4995_1_18 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278458516699349008) (nat_lit 1)

@[reducible] noncomputable def ec81416_4995_1_20 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 84) (nat_lit 1)

@[reducible] noncomputable def ec81416_4995_1_21 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1475739525896764129364) (nat_lit 1)

@[reducible] noncomputable def ec81416_4995_1_24 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 419443320) (nat_lit 1)

@[reducible] noncomputable def ec81416_4995_1_26 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1267650599933081496660954054948) (nat_lit 1)

@[reducible] noncomputable def ec81416_4995_1_27 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 224) (nat_lit 1)

@[reducible] noncomputable def ec81416_4995_1_28 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (nat_lit 1)

@[reducible] noncomputable def ec81416_4995_1_29 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 838861720) (nat_lit 1)

@[reducible] noncomputable def ec81416_4995_1_30 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10995025051708) (nat_lit 1)

@[reducible] noncomputable def ec81416_4995_1_31 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 720569961763831848) (nat_lit 1)

@[reducible] noncomputable def ec81416_4995_1_32 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 96) (nat_lit 1)

@[reducible] noncomputable def ec81416_4995_1_35 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5497512525864) (nat_lit 1)

@[reducible] noncomputable def ec81416_4995_1_36 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19652296647915885970666037048) (nat_lit 1)

@[reducible] noncomputable def ec81416_4995_1_37 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 329848979468800) (nat_lit 1)

@[reducible] noncomputable def ec81416_4995_1_39 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (nat_lit 1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (nat_lit 1)

@[reducible] noncomputable def ec81416_4995_1_42 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 264) (nat_lit 1)

@[reducible] noncomputable def ec81416_4995_1_46 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 37138193799863778771085556760) (nat_lit 1)

@[reducible] noncomputable def ec81416_4995_1_48 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12582916) (nat_lit 1)

@[reducible] noncomputable def ec81416_4995_1_49 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5497512525884) (nat_lit 1)

@[reducible] noncomputable def ec81416_4995_1_50 :
    Real → Real :=
  fun (c : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false c

@[reducible] noncomputable def ec81416_4995_1_51 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 65969774922240) (nat_lit 1)

@[reducible] noncomputable def ec81416_4995_1_52 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)

@[reducible] noncomputable def ec81416_4995_1_53 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 720569961763831888) (nat_lit 1)

@[reducible] noncomputable def ec81416_4995_1_54 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 309475269940474150144441240) (nat_lit 1)

@[reducible] noncomputable def ec81416_4995_1_55 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1267650599933081496592238772516) (nat_lit 1)

@[reducible] noncomputable def ec81416_4995_1_56 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) (nat_lit 1)

@[reducible] noncomputable def ec81416_4995_1_58 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83886132) (nat_lit 1)

@[reducible] noncomputable def ec81416_4995_1_59 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) (nat_lit 1)

@[reducible] noncomputable def ec81416_4995_1_60 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (nat_lit 1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) (nat_lit 1)

@[reducible] noncomputable def ec81416_4995_1_65 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10995025051688) (nat_lit 1)

@[reducible] noncomputable def ec81416_4995_1_67 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 720569961786114068) (nat_lit 1)

@[reducible] noncomputable def ec81416_4995_1_68 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 108) (nat_lit 1)

@[reducible] noncomputable def ec81416_4995_1_70 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 676) (nat_lit 1)

@[reducible] noncomputable def ec81416_4995_1_71 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2748778545172) (nat_lit 1)

@[reducible] noncomputable def ec81416_4995_1_72 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83888720) (nat_lit 1)

@[reducible] noncomputable def ec81416_4995_1_73 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 348274528111636334567940) (nat_lit 1)

@[reducible] noncomputable def ec81416_4995_1_75 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7378697629483820650400) (nat_lit 1)

@[reducible] noncomputable def ec81416_4995_1_83 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 838886360) (nat_lit 1)

@[reducible] noncomputable def ec81416_4995_1_85 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4) (nat_lit 1)

@[reducible] noncomputable def ec81416_4995_1_87 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1475739525896764129284) (nat_lit 1)

@[reducible] noncomputable def ec81416_4995_1_88 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) (nat_lit 1)

@[reducible] noncomputable def ec81416_4995_1_90 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 1) (nat_lit 2)

@[reducible] noncomputable def ec81416_4995_1_93 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (nat_lit 1)

@[reducible] noncomputable def ec81416_4995_1_95 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278458516699349008) ec81416_4995_1_18

@[reducible] noncomputable def ec81416_4995_1_97 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12582916) ec81416_4995_1_48

@[reducible] noncomputable def ec81416_4995_1_98 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7378697629483820652800) ec81416_4995_1_17

@[reducible] noncomputable def ec81416_4995_1_99 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83886200) ec81416_4995_1_11

@[reducible] noncomputable def ec81416_4995_1_100 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 720569961786114068) ec81416_4995_1_67

@[reducible] noncomputable def ec81416_4995_1_101 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5497512525864) ec81416_4995_1_35 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5497512525864) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5497512525864) ec81416_4995_1_35) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5497512525864) ec81416_4995_1_35

@[reducible] noncomputable def ec81416_4995_1_103 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec81416_4995_1_12 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec81416_4995_1_12) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) ec81416_4995_1_12

@[reducible] noncomputable def ec81416_4995_1_104 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 720569961763831848) ec81416_4995_1_31

@[reducible] noncomputable def ec81416_4995_1_105 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec81416_4995_1_12

@[reducible] noncomputable def ec81416_4995_1_106 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10995025051688) ec81416_4995_1_65

@[reducible] noncomputable def ec81416_4995_1_107 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 108) ec81416_4995_1_68 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 108) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 108) ec81416_4995_1_68) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 108) ec81416_4995_1_68

@[reducible] noncomputable def ec81416_4995_1_108 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 329849196485456) ec81416_4995_1_3

@[reducible] noncomputable def ec81416_4995_1_109 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 96) ec81416_4995_1_32

@[reducible] noncomputable def ec81416_4995_1_110 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19652296647915885970666037048) ec81416_4995_1_36

@[reducible] noncomputable def ec81416_4995_1_112 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec81416_4995_1_28

@[reducible] noncomputable def ec81416_4995_1_113 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 720569961763831888) ec81416_4995_1_53

@[reducible] noncomputable def ec81416_4995_1_114 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1267650599933081496592238772516) ec81416_4995_1_55

@[reducible] noncomputable def ec81416_4995_1_117 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2748778545172) ec81416_4995_1_71

@[reducible] noncomputable def ec81416_4995_1_118 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 329848979468800) ec81416_4995_1_37

@[reducible] noncomputable def ec81416_4995_1_119 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 309475269940474150144441240) ec81416_4995_1_54

@[reducible] noncomputable def ec81416_4995_1_120 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 84) ec81416_4995_1_20

@[reducible] noncomputable def ec81416_4995_1_121 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1475739525896764129364) ec81416_4995_1_21

@[reducible] noncomputable def ec81416_4995_1_122 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5497512525884) ec81416_4995_1_49

@[reducible] noncomputable def ec81416_4995_1_123 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) ec81416_4995_1_28 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec81416_4995_1_28) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) ec81416_4995_1_28

@[reducible] noncomputable def ec81416_4995_1_124 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1475739525896764129284) ec81416_4995_1_87

@[reducible] noncomputable def ec81416_4995_1_125 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 224) ec81416_4995_1_27

@[reducible] noncomputable def ec81416_4995_1_126 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5497512525864) ec81416_4995_1_35

@[reducible] noncomputable def ec81416_4995_1_127 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) ec81416_4995_1_52

@[reducible] noncomputable def ec81416_4995_1_128 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 65969774922240) ec81416_4995_1_51

@[reducible] noncomputable def ec81416_4995_1_129 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 108) ec81416_4995_1_68

@[reducible] noncomputable def ec81416_4995_1_130 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) ec81416_4995_1_56

@[reducible] noncomputable def ec81416_4995_1_131 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7378697629483820650400) ec81416_4995_1_75

@[reducible] noncomputable def ec81416_4995_1_132 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1267650599933081496660954054948) ec81416_4995_1_26

@[reducible] noncomputable def ec81416_4995_1_133 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83886132) ec81416_4995_1_58

@[reducible] noncomputable def ec81416_4995_1_134 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 676) ec81416_4995_1_70

@[reducible] noncomputable def ec81416_4995_1_135 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2535301200161310898501254644004) ec81416_4995_1_16

@[reducible] noncomputable def ec81416_4995_1_136 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10995025051708) ec81416_4995_1_30

@[reducible] noncomputable def ec81416_4995_1_137 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 419443320) ec81416_4995_1_24

@[reducible] noncomputable def ec81416_4995_1_138 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 264) ec81416_4995_1_42

@[reducible] noncomputable def ec81416_4995_1_139 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 348274528111636334567940) ec81416_4995_1_73

@[reducible] noncomputable def ec81416_4995_1_140 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 838886360) ec81416_4995_1_83

@[reducible] noncomputable def ec81416_4995_1_141 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) ec81416_4995_1_59

@[reducible] noncomputable def ec81416_4995_1_142 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 46468086191437308910507520) ec81416_4995_1_14

@[reducible] noncomputable def ec81416_4995_1_143 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83888720) ec81416_4995_1_72

@[reducible] noncomputable def ec81416_4995_1_145 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83886280) ec81416_4995_1_7

@[reducible] noncomputable def ec81416_4995_1_147 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) ec81416_4995_1_88

@[reducible] noncomputable def ec81416_4995_1_148 :
    Real → Real :=
  fun (c : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) (ec81416_4995_1_50 c)

@[reducible] noncomputable def ec81416_4995_1_149 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 838861720) ec81416_4995_1_29

@[reducible] noncomputable def ec81416_4995_1_150 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 37138193799863778771085556760) ec81416_4995_1_46

@[reducible] noncomputable def ec81416_4995_1_174 :
    Nat → Real :=
  fun (D : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec81416_4995_1_91 D)

@[reducible] noncomputable def ec81416_4995_1_179 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7378697629483820652800) ec81416_4995_1_98

@[reducible] noncomputable def ec81416_4995_1_180 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 838861720) ec81416_4995_1_149

@[reducible] noncomputable def ec81416_4995_1_181 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 720569961763831888) ec81416_4995_1_113

@[reducible] noncomputable def ec81416_4995_1_183 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1267650599933081496592238772516) ec81416_4995_1_114

@[reducible] noncomputable def ec81416_4995_1_184 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 329848979468800) ec81416_4995_1_118

@[reducible] noncomputable def ec81416_4995_1_185 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278458516699349008) ec81416_4995_1_95

@[reducible] noncomputable def ec81416_4995_1_186 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 419443320) ec81416_4995_1_137

@[reducible] noncomputable def ec81416_4995_1_187 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10995025051688) ec81416_4995_1_106

@[reducible] noncomputable def ec81416_4995_1_188 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec81416_4995_1_112

@[reducible] noncomputable def ec81416_4995_1_189 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 37138193799863778771085556760) ec81416_4995_1_150

@[reducible] noncomputable def ec81416_4995_1_190 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10995025051708) ec81416_4995_1_136

@[reducible] noncomputable def ec81416_4995_1_191 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 838886360) ec81416_4995_1_140

@[reducible] noncomputable def ec81416_4995_1_193 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) ec81416_4995_1_112 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec81416_4995_1_112) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) ec81416_4995_1_112

@[reducible] noncomputable def ec81416_4995_1_194 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 720569961786114068) ec81416_4995_1_100

@[reducible] noncomputable def ec81416_4995_1_196 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 309475269940474150144441240) ec81416_4995_1_119

@[reducible] noncomputable def ec81416_4995_1_198 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83886132) ec81416_4995_1_133

@[reducible] noncomputable def ec81416_4995_1_199 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 224) ec81416_4995_1_125

@[reducible] noncomputable def ec81416_4995_1_202 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5497512525864) ec81416_4995_1_126 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5497512525864) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5497512525864) ec81416_4995_1_126) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5497512525864) ec81416_4995_1_126

@[reducible] noncomputable def ec81416_4995_1_203 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 65969774922240) ec81416_4995_1_128

@[reducible] noncomputable def ec81416_4995_1_207 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12582916) ec81416_4995_1_97

@[reducible] noncomputable def ec81416_4995_1_208 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 108) ec81416_4995_1_129

@[reducible] noncomputable def ec81416_4995_1_209 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2748778545172) ec81416_4995_1_117

@[reducible] noncomputable def ec81416_4995_1_210 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 46468086191437308910507520) ec81416_4995_1_142

@[reducible] noncomputable def ec81416_4995_1_211 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1475739525896764129364) ec81416_4995_1_121

@[reducible] noncomputable def ec81416_4995_1_212 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7378697629483820650400) ec81416_4995_1_131

@[reducible] noncomputable def ec81416_4995_1_217 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83886280) ec81416_4995_1_145

@[reducible] noncomputable def ec81416_4995_1_218 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec81416_4995_1_105

@[reducible] noncomputable def ec81416_4995_1_220 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1267650599933081496660954054948) ec81416_4995_1_132

@[reducible] noncomputable def ec81416_4995_1_222 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 329849196485456) ec81416_4995_1_108

@[reducible] noncomputable def ec81416_4995_1_224 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5497512525884) ec81416_4995_1_122

@[reducible] noncomputable def ec81416_4995_1_225 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 96) ec81416_4995_1_109

@[reducible] noncomputable def ec81416_4995_1_226 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 264) ec81416_4995_1_138

@[reducible] noncomputable def ec81416_4995_1_228 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19652296647915885970666037048) ec81416_4995_1_110

@[reducible] noncomputable def ec81416_4995_1_232 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5497512525864) ec81416_4995_1_126

@[reducible] noncomputable def ec81416_4995_1_235 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 348274528111636334567940) ec81416_4995_1_139

@[reducible] noncomputable def ec81416_4995_1_237 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83886200) ec81416_4995_1_99

@[reducible] noncomputable def ec81416_4995_1_238 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) ec81416_4995_1_141

@[reducible] noncomputable def ec81416_4995_1_239 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec81416_4995_1_105 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec81416_4995_1_105

@[reducible] noncomputable def ec81416_4995_1_240 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2535301200161310898501254644004) ec81416_4995_1_135

@[reducible] noncomputable def ec81416_4995_1_242 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83888720) ec81416_4995_1_143

@[reducible] noncomputable def ec81416_4995_1_243 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec81416_4995_1_105 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec81416_4995_1_105) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) ec81416_4995_1_105

@[reducible] noncomputable def ec81416_4995_1_246 :
    Nat → Real :=
  fun (D : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) (ec81416_4995_1_174 D)

@[reducible] noncomputable def ec81416_4995_1_273 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec81416_4995_1_153

@[reducible] noncomputable def ec81416_4995_1_297 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1267650599933081496660954054948) ec81416_4995_1_220

@[reducible] noncomputable def ec81416_4995_1_298 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 348274528111636334567940) ec81416_4995_1_235

@[reducible] noncomputable def ec81416_4995_1_299 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 65969774922240) ec81416_4995_1_203

@[reducible] noncomputable def ec81416_4995_1_310 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7378697629483820650400) ec81416_4995_1_212

@[reducible] noncomputable def ec81416_4995_1_313 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 46468086191437308910507520) ec81416_4995_1_210

@[reducible] noncomputable def ec81416_4995_1_314 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19652296647915885970666037048) ec81416_4995_1_228

@[reducible] noncomputable def ec81416_4995_1_317 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83886280) ec81416_4995_1_217

@[reducible] noncomputable def ec81416_4995_1_320 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec81416_4995_1_188

@[reducible] noncomputable def ec81416_4995_1_321 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec81416_4995_1_218 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec81416_4995_1_218

@[reducible] noncomputable def ec81416_4995_1_325 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83886200) ec81416_4995_1_237

@[reducible] noncomputable def ec81416_4995_1_326 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 329848979468800) ec81416_4995_1_184

@[reducible] noncomputable def ec81416_4995_1_328 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278458516699349008) ec81416_4995_1_185

@[reducible] noncomputable def ec81416_4995_1_332 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 96) ec81416_4995_1_225

@[reducible] noncomputable def ec81416_4995_1_343 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 720569961763831888) ec81416_4995_1_181

@[reducible] noncomputable def ec81416_4995_1_344 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5497512525864) ec81416_4995_1_232 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5497512525864) ec81416_4995_1_232

@[reducible] noncomputable def ec81416_4995_1_347 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 108) ec81416_4995_1_208 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 108) ec81416_4995_1_208

@[reducible] noncomputable def ec81416_4995_1_349 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7378697629483820652800) ec81416_4995_1_179

@[reducible] noncomputable def ec81416_4995_1_357 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83888720) ec81416_4995_1_242

@[reducible] noncomputable def ec81416_4995_1_370 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 838886360) ec81416_4995_1_191

@[reducible] noncomputable def ec81416_4995_1_371 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 419443320) ec81416_4995_1_186

@[reducible] noncomputable def ec81416_4995_1_375 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2535301200161310898501254644004) ec81416_4995_1_240

@[reducible] noncomputable def ec81416_4995_1_376 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 838861720) ec81416_4995_1_180

@[reducible] noncomputable def ec81416_4995_1_380 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 329849196485456) ec81416_4995_1_222

@[reducible] noncomputable def ec81416_4995_1_385 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 309475269940474150144441240) ec81416_4995_1_196

@[reducible] noncomputable def ec81416_4995_1_386 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 37138193799863778771085556760) ec81416_4995_1_189

@[reducible] noncomputable def ec81416_4995_1_389 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1267650599933081496592238772516) ec81416_4995_1_183

@[reducible] noncomputable def ec81416_4995_1_410 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 720569961763831888) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 720569961763831888) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 720569961763831888) (nat_lit 1) ec81416_4995_1_153 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 720569961763831888))

@[reducible] noncomputable def ec81416_4995_1_411 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 329849196485456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 329849196485456) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 329849196485456) (nat_lit 1) ec81416_4995_1_153 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 329849196485456))

@[reducible] noncomputable def ec81416_4995_1_412 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2535301200161310898501254644004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2535301200161310898501254644004) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2535301200161310898501254644004) (nat_lit 1) ec81416_4995_1_153 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2535301200161310898501254644004))

@[reducible] noncomputable def ec81416_4995_1_413 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1475739525896764129284) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1475739525896764129284) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1475739525896764129284) (nat_lit 1) ec81416_4995_1_153 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1475739525896764129284))

@[reducible] noncomputable def ec81416_4995_1_418 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 108) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 108) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 108) (nat_lit 1) ec81416_4995_1_153 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 108))

@[reducible] noncomputable def ec81416_4995_1_421 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10995025051708) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10995025051708) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 10995025051708) (nat_lit 1) ec81416_4995_1_153 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 10995025051708))

@[reducible] noncomputable def ec81416_4995_1_424 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7378697629483820652800) ec81416_4995_1_349

@[reducible] noncomputable def ec81416_4995_1_429 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4194308) (nat_lit 1) ec81416_4995_1_153 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4194308))

@[reducible] noncomputable def ec81416_4995_1_433 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 676) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 676) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 676) (nat_lit 1) ec81416_4995_1_153 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 676))

@[reducible] noncomputable def ec81416_4995_1_435 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19652296647915885970666037048) ec81416_4995_1_314

@[reducible] noncomputable def ec81416_4995_1_437 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 838886360) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 838886360) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 838886360) (nat_lit 1) ec81416_4995_1_153 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 838886360))

@[reducible] noncomputable def ec81416_4995_1_438 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7378697629483820650400) ec81416_4995_1_310

@[reducible] noncomputable def ec81416_4995_1_439 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2748778545172) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2748778545172) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2748778545172) (nat_lit 1) ec81416_4995_1_153 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2748778545172))

@[reducible] noncomputable def ec81416_4995_1_441 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 329848979468800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 329848979468800) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 329848979468800) (nat_lit 1) ec81416_4995_1_153 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 329848979468800))

@[reducible] noncomputable def ec81416_4995_1_444 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5497512525864) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5497512525864) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5497512525864) (nat_lit 1) ec81416_4995_1_153 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5497512525864))

@[reducible] noncomputable def ec81416_4995_1_447 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 1) ec81416_4995_1_153 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8))

@[reducible] noncomputable def ec81416_4995_1_448 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10995025051688) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10995025051688) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 10995025051688) (nat_lit 1) ec81416_4995_1_153 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 10995025051688))

@[reducible] noncomputable def ec81416_4995_1_452 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 108) ec81416_4995_1_129 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 108) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 108) ec81416_4995_1_129) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 108) ec81416_4995_1_129 ec81416_4995_1_93

@[reducible] noncomputable def ec81416_4995_1_457 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83886132) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83886132) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 83886132) (nat_lit 1) ec81416_4995_1_153 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 83886132))

@[reducible] noncomputable def ec81416_4995_1_458 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2535301200161310898501254644004) ec81416_4995_1_375

@[reducible] noncomputable def ec81416_4995_1_459 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7378697629483820650400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7378697629483820650400) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7378697629483820650400) (nat_lit 1) ec81416_4995_1_153 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 7378697629483820650400))

@[reducible] noncomputable def ec81416_4995_1_460 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 65969774922240) ec81416_4995_1_299

@[reducible] noncomputable def ec81416_4995_1_461 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 37138193799863778771085556760) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 37138193799863778771085556760) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 37138193799863778771085556760) (nat_lit 1) ec81416_4995_1_153 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 37138193799863778771085556760))

@[reducible] noncomputable def ec81416_4995_1_466 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83886280) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83886280) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 83886280) (nat_lit 1) ec81416_4995_1_153 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 83886280))

@[reducible] noncomputable def ec81416_4995_1_469 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 348274528111636334567940) ec81416_4995_1_298

@[reducible] noncomputable def ec81416_4995_1_471 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 46468086191437308910507520) ec81416_4995_1_313

@[reducible] noncomputable def ec81416_4995_1_473 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 329849196485456) ec81416_4995_1_380

@[reducible] noncomputable def ec81416_4995_1_474 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 19652296647915885970666037048) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19652296647915885970666037048) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 19652296647915885970666037048) (nat_lit 1) ec81416_4995_1_153 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 19652296647915885970666037048))

@[reducible] noncomputable def ec81416_4995_1_476 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83886200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83886200) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 83886200) (nat_lit 1) ec81416_4995_1_153 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 83886200))

@[reducible] noncomputable def ec81416_4995_1_481 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278458516699349008) ec81416_4995_1_328

@[reducible] noncomputable def ec81416_4995_1_487 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 65969774922240) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 65969774922240) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 65969774922240) (nat_lit 1) ec81416_4995_1_153 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 65969774922240))

@[reducible] noncomputable def ec81416_4995_1_489 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) (nat_lit 1) ec81416_4995_1_153 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680))

@[reducible] noncomputable def ec81416_4995_1_490 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 309475269940474150144441240) ec81416_4995_1_385

@[reducible] noncomputable def ec81416_4995_1_491 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1267650599933081496592238772516) ec81416_4995_1_389

@[reducible] noncomputable def ec81416_4995_1_493 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12582916) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12582916) (nat_lit 1) ec81416_4995_1_153 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12582916))

@[reducible] noncomputable def ec81416_4995_1_494 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 37138193799863778771085556760) ec81416_4995_1_386

@[reducible] noncomputable def ec81416_4995_1_496 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1475739525896764129364) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1475739525896764129364) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1475739525896764129364) (nat_lit 1) ec81416_4995_1_153 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1475739525896764129364))

@[reducible] noncomputable def ec81416_4995_1_497 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1267650599933081496592238772516) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1267650599933081496592238772516) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1267650599933081496592238772516) (nat_lit 1) ec81416_4995_1_153 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1267650599933081496592238772516))

@[reducible] noncomputable def ec81416_4995_1_498 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 96) ec81416_4995_1_332

@[reducible] noncomputable def ec81416_4995_1_499 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7378697629483820652800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7378697629483820652800) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7378697629483820652800) (nat_lit 1) ec81416_4995_1_153 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 7378697629483820652800))

@[reducible] noncomputable def ec81416_4995_1_502 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1267650599933081496660954054948) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1267650599933081496660954054948) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1267650599933081496660954054948) (nat_lit 1) ec81416_4995_1_153 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1267650599933081496660954054948))

@[reducible] noncomputable def ec81416_4995_1_503 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 329848979468800) ec81416_4995_1_326

@[reducible] noncomputable def ec81416_4995_1_505 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5497512525884) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5497512525884) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5497512525884) (nat_lit 1) ec81416_4995_1_153 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5497512525884))

@[reducible] noncomputable def ec81416_4995_1_507 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1267650599933081496660954054948) ec81416_4995_1_297

@[reducible] noncomputable def ec81416_4995_1_512 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83888720) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83888720) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 83888720) (nat_lit 1) ec81416_4995_1_153 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 83888720))

@[reducible] noncomputable def ec81416_4995_1_517 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4835703278458516699349008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278458516699349008) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4835703278458516699349008) (nat_lit 1) ec81416_4995_1_153 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4835703278458516699349008))

@[reducible] noncomputable def ec81416_4995_1_518 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 720569961786114068) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 720569961786114068) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 720569961786114068) (nat_lit 1) ec81416_4995_1_153 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 720569961786114068))

@[reducible] noncomputable def ec81416_4995_1_521 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 720569961763831848) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 720569961763831848) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 720569961763831848) (nat_lit 1) ec81416_4995_1_153 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 720569961763831848))

@[reducible] noncomputable def ec81416_4995_1_522 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 309475269940474150144441240) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 309475269940474150144441240) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 309475269940474150144441240) (nat_lit 1) ec81416_4995_1_153 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 309475269940474150144441240))

@[reducible] noncomputable def ec81416_4995_1_535 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7378697629483820652800) ec81416_4995_1_424

@[reducible] noncomputable def ec81416_4995_1_540 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 329848979468800) ec81416_4995_1_503

@[reducible] noncomputable def ec81416_4995_1_542 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 96) ec81416_4995_1_498

@[reducible] noncomputable def ec81416_4995_1_546 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 348274528111636334567940) ec81416_4995_1_469

@[reducible] noncomputable def ec81416_4995_1_557 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2535301200161310898501254644004) ec81416_4995_1_458

@[reducible] noncomputable def ec81416_4995_1_561 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19652296647915885970666037048) ec81416_4995_1_435

@[reducible] noncomputable def ec81416_4995_1_567 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278458516699349008) ec81416_4995_1_481

@[reducible] noncomputable def ec81416_4995_1_570 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 37138193799863778771085556760) ec81416_4995_1_494

@[reducible] noncomputable def ec81416_4995_1_575 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 46468086191437308910507520) ec81416_4995_1_471

@[reducible] noncomputable def ec81416_4995_1_576 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7378697629483820650400) ec81416_4995_1_438

@[reducible] noncomputable def ec81416_4995_1_581 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1267650599933081496660954054948) ec81416_4995_1_507

@[reducible] noncomputable def ec81416_4995_1_591 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1267650599933081496592238772516) ec81416_4995_1_491

@[reducible] noncomputable def ec81416_4995_1_593 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 65969774922240) ec81416_4995_1_460

@[reducible] noncomputable def ec81416_4995_1_597 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 329849196485456) ec81416_4995_1_473

@[reducible] noncomputable def ec81416_4995_1_612 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 309475269940474150144441240) ec81416_4995_1_490

@[reducible] noncomputable def ec81416_4995_1_617 :
    Nat → Real → Real :=
  fun (D : Nat) (c : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelope (ec81416_4995_1_148 c) (ec81416_4995_1_246 D)

@[reducible] noncomputable def ec81416_4995_1_622 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278458516699349008) ec81416_4995_1_567

@[reducible] noncomputable def ec81416_4995_1_630 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2535301200161310898501254644004) ec81416_4995_1_557

@[reducible] noncomputable def ec81416_4995_1_636 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1267650599933081496592238772516) ec81416_4995_1_591

@[reducible] noncomputable def ec81416_4995_1_637 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 37138193799863778771085556760) ec81416_4995_1_570

@[reducible] noncomputable def ec81416_4995_1_639 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 329849196485456) ec81416_4995_1_597

@[reducible] noncomputable def ec81416_4995_1_641 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1267650599933081496660954054948) ec81416_4995_1_581

@[reducible] noncomputable def ec81416_4995_1_645 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 46468086191437308910507520) ec81416_4995_1_575

@[reducible] noncomputable def ec81416_4995_1_649 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19652296647915885970666037048) ec81416_4995_1_561

@[reducible] noncomputable def ec81416_4995_1_652 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 96) ec81416_4995_1_542

@[reducible] noncomputable def ec81416_4995_1_653 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 348274528111636334567940) ec81416_4995_1_546

@[reducible] noncomputable def ec81416_4995_1_658 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7378697629483820650400) ec81416_4995_1_576

@[reducible] noncomputable def ec81416_4995_1_659 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 65969774922240) ec81416_4995_1_593

@[reducible] noncomputable def ec81416_4995_1_661 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 329848979468800) ec81416_4995_1_540

@[reducible] noncomputable def ec81416_4995_1_665 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 309475269940474150144441240) ec81416_4995_1_612

@[reducible] noncomputable def ec81416_4995_1_668 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7378697629483820652800) ec81416_4995_1_535

@[reducible] noncomputable def ec81416_4995_1_674 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7378697629483820650400) ec81416_4995_1_658

@[reducible] noncomputable def ec81416_4995_1_676 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1267650599933081496592238772516) ec81416_4995_1_636

@[reducible] noncomputable def ec81416_4995_1_679 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 96) ec81416_4995_1_652

@[reducible] noncomputable def ec81416_4995_1_684 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2535301200161310898501254644004) ec81416_4995_1_630

@[reducible] noncomputable def ec81416_4995_1_685 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 309475269940474150144441240) ec81416_4995_1_665

@[reducible] noncomputable def ec81416_4995_1_686 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 329848979468800) ec81416_4995_1_661

@[reducible] noncomputable def ec81416_4995_1_687 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1267650599933081496660954054948) ec81416_4995_1_641

@[reducible] noncomputable def ec81416_4995_1_688 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 348274528111636334567940) ec81416_4995_1_653

@[reducible] noncomputable def ec81416_4995_1_689 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 37138193799863778771085556760) ec81416_4995_1_637

@[reducible] noncomputable def ec81416_4995_1_695 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 46468086191437308910507520) ec81416_4995_1_645

@[reducible] noncomputable def ec81416_4995_1_696 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7378697629483820652800) ec81416_4995_1_668

@[reducible] noncomputable def ec81416_4995_1_698 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19652296647915885970666037048) ec81416_4995_1_649

@[reducible] noncomputable def ec81416_4995_1_709 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 329849196485456) ec81416_4995_1_639

@[reducible] noncomputable def ec81416_4995_1_715 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 65969774922240) ec81416_4995_1_659

@[reducible] noncomputable def ec81416_4995_1_722 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2535301200161310898501254644004) ec81416_4995_1_684

@[reducible] noncomputable def ec81416_4995_1_725 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 329848979468800) ec81416_4995_1_686

@[reducible] noncomputable def ec81416_4995_1_728 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19652296647915885970666037048) ec81416_4995_1_698

@[reducible] noncomputable def ec81416_4995_1_729 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 309475269940474150144441240) ec81416_4995_1_685

@[reducible] noncomputable def ec81416_4995_1_731 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 348274528111636334567940) ec81416_4995_1_688

@[reducible] noncomputable def ec81416_4995_1_732 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 96) ec81416_4995_1_679

@[reducible] noncomputable def ec81416_4995_1_734 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 65969774922240) ec81416_4995_1_715

@[reducible] noncomputable def ec81416_4995_1_742 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 329849196485456) ec81416_4995_1_709

@[reducible] noncomputable def ec81416_4995_1_743 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7378697629483820650400) ec81416_4995_1_674

@[reducible] noncomputable def ec81416_4995_1_744 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 37138193799863778771085556760) ec81416_4995_1_689

@[reducible] noncomputable def ec81416_4995_1_746 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1267650599933081496592238772516) ec81416_4995_1_676

@[reducible] noncomputable def ec81416_4995_1_747 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 46468086191437308910507520) ec81416_4995_1_695

@[reducible] noncomputable def ec81416_4995_1_748 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7378697629483820652800) ec81416_4995_1_696

@[reducible] noncomputable def ec81416_4995_1_750 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1267650599933081496660954054948) ec81416_4995_1_687

@[reducible] noncomputable def ec81416_4995_1_756 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 108) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 108) ec81416_4995_1_68) :=
  ec81416_4995_1_107 ec81416_4995_1_90 ec81416_4995_1_418

@[reducible] noncomputable def ec81416_4995_1_761 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7378697629483820652800) ec81416_4995_1_748

@[reducible] noncomputable def ec81416_4995_1_763 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec81416_4995_1_741

@[reducible] noncomputable def ec81416_4995_1_765 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 348274528111636334567940) ec81416_4995_1_731

@[reducible] noncomputable def ec81416_4995_1_766 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 46468086191437308910507520) ec81416_4995_1_747

@[reducible] noncomputable def ec81416_4995_1_767 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1267650599933081496660954054948) ec81416_4995_1_750

@[reducible] noncomputable def ec81416_4995_1_774 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19652296647915885970666037048) ec81416_4995_1_728

@[reducible] noncomputable def ec81416_4995_1_775 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 309475269940474150144441240) ec81416_4995_1_729

@[reducible] noncomputable def ec81416_4995_1_780 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2535301200161310898501254644004) ec81416_4995_1_722

@[reducible] noncomputable def ec81416_4995_1_782 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 37138193799863778771085556760) ec81416_4995_1_744

@[reducible] noncomputable def ec81416_4995_1_783 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7378697629483820650400) ec81416_4995_1_743

@[reducible] noncomputable def ec81416_4995_1_784 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1267650599933081496592238772516) ec81416_4995_1_746

@[reducible] noncomputable def ec81416_4995_1_785 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 329849196485456) ec81416_4995_1_742

@[reducible] noncomputable def ec81416_4995_1_791 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 46468086191437308910507520) ec81416_4995_1_766

@[reducible] noncomputable def ec81416_4995_1_794 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1267650599933081496592238772516) ec81416_4995_1_784

@[reducible] noncomputable def ec81416_4995_1_798 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2535301200161310898501254644004) ec81416_4995_1_780

@[reducible] noncomputable def ec81416_4995_1_803 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1267650599933081496660954054948) ec81416_4995_1_767

@[reducible] noncomputable def ec81416_4995_1_807 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 37138193799863778771085556760) ec81416_4995_1_782

@[reducible] noncomputable def ec81416_4995_1_809 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7378697629483820652800) ec81416_4995_1_761

@[reducible] noncomputable def ec81416_4995_1_810 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19652296647915885970666037048) ec81416_4995_1_774

@[reducible] noncomputable def ec81416_4995_1_822 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 309475269940474150144441240) ec81416_4995_1_775

@[reducible] noncomputable def ec81416_4995_1_825 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7378697629483820650400) ec81416_4995_1_783

@[reducible] noncomputable def ec81416_4995_1_828 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83888720) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83888720) ec81416_4995_1_72) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 83888720) ec81416_4995_1_72 ec81416_4995_1_273 ec81416_4995_1_512

@[reducible] noncomputable def ec81416_4995_1_829 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 838886360) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 838886360) ec81416_4995_1_83) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 838886360) ec81416_4995_1_83 ec81416_4995_1_273 ec81416_4995_1_437

@[reducible] noncomputable def ec81416_4995_1_834 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19652296647915885970666037048) ec81416_4995_1_810

@[reducible] noncomputable def ec81416_4995_1_837 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 309475269940474150144441240) ec81416_4995_1_822

@[reducible] noncomputable def ec81416_4995_1_840 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7378697629483820650400) ec81416_4995_1_825

@[reducible] noncomputable def ec81416_4995_1_844 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7378697629483820652800) ec81416_4995_1_809

@[reducible] noncomputable def ec81416_4995_1_846 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 46468086191437308910507520) ec81416_4995_1_791

@[reducible] noncomputable def ec81416_4995_1_850 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2535301200161310898501254644004) ec81416_4995_1_798

@[reducible] noncomputable def ec81416_4995_1_860 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1267650599933081496660954054948) ec81416_4995_1_803

@[reducible] noncomputable def ec81416_4995_1_863 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 37138193799863778771085556760) ec81416_4995_1_807

@[reducible] noncomputable def ec81416_4995_1_864 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1267650599933081496592238772516) ec81416_4995_1_794

@[reducible] noncomputable def ec81416_4995_1_881 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 37138193799863778771085556760) ec81416_4995_1_863

@[reducible] noncomputable def ec81416_4995_1_889 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2535301200161310898501254644004) ec81416_4995_1_850

@[reducible] noncomputable def ec81416_4995_1_892 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1267650599933081496660954054948) ec81416_4995_1_860

@[reducible] noncomputable def ec81416_4995_1_899 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1267650599933081496592238772516) ec81416_4995_1_864

@[reducible] noncomputable def ec81416_4995_1_900 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7378697629483820650400) ec81416_4995_1_840

@[reducible] noncomputable def ec81416_4995_1_901 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 309475269940474150144441240) ec81416_4995_1_837

@[reducible] noncomputable def ec81416_4995_1_909 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7378697629483820652800) ec81416_4995_1_844

@[reducible] noncomputable def ec81416_4995_1_911 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19652296647915885970666037048) ec81416_4995_1_834

@[reducible] noncomputable def ec81416_4995_1_928 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 37138193799863778771085556760) ec81416_4995_1_881

@[reducible] noncomputable def ec81416_4995_1_938 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1267650599933081496660954054948) ec81416_4995_1_892

@[reducible] noncomputable def ec81416_4995_1_939 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19652296647915885970666037048) ec81416_4995_1_911

@[reducible] noncomputable def ec81416_4995_1_943 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2535301200161310898501254644004) ec81416_4995_1_889

@[reducible] noncomputable def ec81416_4995_1_945 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1267650599933081496592238772516) ec81416_4995_1_899

@[reducible] noncomputable def ec81416_4995_1_952 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 309475269940474150144441240) ec81416_4995_1_901

@[reducible] noncomputable def ec81416_4995_1_967 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 108) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 108) ec81416_4995_1_129) :=
  ec81416_4995_1_452 ec81416_4995_1_756

@[reducible] noncomputable def ec81416_4995_1_983 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19652296647915885970666037048) ec81416_4995_1_939

@[reducible] noncomputable def ec81416_4995_1_984 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1267650599933081496592238772516) ec81416_4995_1_945

@[reducible] noncomputable def ec81416_4995_1_987 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2535301200161310898501254644004) ec81416_4995_1_943

@[reducible] noncomputable def ec81416_4995_1_992 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 309475269940474150144441240) ec81416_4995_1_952

@[reducible] noncomputable def ec81416_4995_1_1001 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1267650599933081496660954054948) ec81416_4995_1_938

@[reducible] noncomputable def ec81416_4995_1_1006 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 37138193799863778771085556760) ec81416_4995_1_928

@[reducible] noncomputable def ec81416_4995_1_1014 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 37138193799863778771085556760) ec81416_4995_1_1006

@[reducible] noncomputable def ec81416_4995_1_1031 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2535301200161310898501254644004) ec81416_4995_1_987

@[reducible] noncomputable def ec81416_4995_1_1039 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19652296647915885970666037048) ec81416_4995_1_983

@[reducible] noncomputable def ec81416_4995_1_1040 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1267650599933081496660954054948) ec81416_4995_1_1001

@[reducible] noncomputable def ec81416_4995_1_1042 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1267650599933081496592238772516) ec81416_4995_1_984

@[reducible] noncomputable def ec81416_4995_1_1043 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 309475269940474150144441240) ec81416_4995_1_992

@[reducible] noncomputable def ec81416_4995_1_1062 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1267650599933081496660954054948) ec81416_4995_1_1040

@[reducible] noncomputable def ec81416_4995_1_1073 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12582916) ec81416_4995_1_48) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12582916) ec81416_4995_1_48 ec81416_4995_1_741 ec81416_4995_1_493

@[reducible] noncomputable def ec81416_4995_1_1074 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 309475269940474150144441240) ec81416_4995_1_1043

@[reducible] noncomputable def ec81416_4995_1_1075 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1267650599933081496592238772516) ec81416_4995_1_1042

@[reducible] noncomputable def ec81416_4995_1_1085 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 37138193799863778771085556760) ec81416_4995_1_1014

@[reducible] noncomputable def ec81416_4995_1_1086 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19652296647915885970666037048) ec81416_4995_1_1039

@[reducible] noncomputable def ec81416_4995_1_1091 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2535301200161310898501254644004) ec81416_4995_1_1031

@[reducible] noncomputable def ec81416_4995_1_1102 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7378697629483820652800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7378697629483820652800) ec81416_4995_1_17) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7378697629483820652800) ec81416_4995_1_17 ec81416_4995_1_763 ec81416_4995_1_499

@[reducible] noncomputable def ec81416_4995_1_1104 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1267650599933081496592238772516) ec81416_4995_1_1075

@[reducible] noncomputable def ec81416_4995_1_1105 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 37138193799863778771085556760) ec81416_4995_1_1085

@[reducible] noncomputable def ec81416_4995_1_1111 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7378697629483820650400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7378697629483820650400) ec81416_4995_1_75) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7378697629483820650400) ec81416_4995_1_75 ec81416_4995_1_763 ec81416_4995_1_459

@[reducible] noncomputable def ec81416_4995_1_1112 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 676) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 676) ec81416_4995_1_70) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 676) ec81416_4995_1_70 ec81416_4995_1_763 ec81416_4995_1_433

@[reducible] noncomputable def ec81416_4995_1_1113 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 309475269940474150144441240) ec81416_4995_1_1074

@[reducible] noncomputable def ec81416_4995_1_1117 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2535301200161310898501254644004) ec81416_4995_1_1091

@[reducible] noncomputable def ec81416_4995_1_1124 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19652296647915885970666037048) ec81416_4995_1_1086

@[reducible] noncomputable def ec81416_4995_1_1125 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 108) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 108) ec81416_4995_1_68) :=
  ec81416_4995_1_107 ec81416_4995_1_763 ec81416_4995_1_418

@[reducible] noncomputable def ec81416_4995_1_1127 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) ec81416_4995_1_88) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) ec81416_4995_1_88 ec81416_4995_1_763 ec81416_4995_1_489

@[reducible] noncomputable def ec81416_4995_1_1130 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1267650599933081496660954054948) ec81416_4995_1_1062

@[reducible] noncomputable def ec81416_4995_1_1139 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2535301200161310898501254644004) ec81416_4995_1_1117

@[reducible] noncomputable def ec81416_4995_1_1148 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1267650599933081496660954054948) ec81416_4995_1_1130

@[reducible] noncomputable def ec81416_4995_1_1152 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1267650599933081496592238772516) ec81416_4995_1_1104

@[reducible] noncomputable def ec81416_4995_1_1157 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19652296647915885970666037048) ec81416_4995_1_1124

@[reducible] noncomputable def ec81416_4995_1_1166 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  ec81416_4995_1_347 ec81416_4995_1_967

@[reducible] noncomputable def ec81416_4995_1_1178 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1267650599933081496592238772516) ec81416_4995_1_1152

@[reducible] noncomputable def ec81416_4995_1_1182 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2535301200161310898501254644004) ec81416_4995_1_1139

@[reducible] noncomputable def ec81416_4995_1_1191 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1267650599933081496660954054948) ec81416_4995_1_1148

@[reducible] noncomputable def ec81416_4995_1_1197 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1267650599933081496660954054948) ec81416_4995_1_1191

@[reducible] noncomputable def ec81416_4995_1_1198 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2535301200161310898501254644004) ec81416_4995_1_1182

@[reducible] noncomputable def ec81416_4995_1_1208 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1267650599933081496592238772516) ec81416_4995_1_1178

@[reducible] noncomputable def ec81416_4995_1_1220 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 676) ec81416_4995_1_134 ec81416_4995_1_1112

@[reducible] noncomputable def ec81416_4995_1_1221 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec81416_4995_1_147 ec81416_4995_1_1127

@[reducible] noncomputable def ec81416_4995_1_1246 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2535301200161310898501254644004) ec81416_4995_1_1198

@[reducible] noncomputable def ec81416_4995_1_1249 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1267650599933081496660954054948) ec81416_4995_1_1197

@[reducible] noncomputable def ec81416_4995_1_1250 :
    Nat → Real → Real :=
  fun (D : Nat) (c : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelope ec81416_4995_1_963 (ec81416_4995_1_617 D c)

@[reducible] noncomputable def ec81416_4995_1_1298 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 108) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 108) ec81416_4995_1_129) :=
  ec81416_4995_1_452 ec81416_4995_1_1125

@[reducible] noncomputable def ec81416_4995_1_1362 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83888720) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83888720) ec81416_4995_1_143) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 83888720) ec81416_4995_1_143 ec81416_4995_1_763 ec81416_4995_1_828

@[reducible] noncomputable def ec81416_4995_1_1419 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  ec81416_4995_1_347 ec81416_4995_1_1298

@[reducible] noncomputable def ec81416_4995_1_1472 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) ec81416_4995_1_56) :=
  fun (D : Nat) (c : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4194308) ec81416_4995_1_56 (ec81416_4995_1_1250 D c) ec81416_4995_1_429

@[reducible] noncomputable def ec81416_4995_1_1535 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (D : Nat) (c : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4194308) ec81416_4995_1_130 (ec81416_4995_1_1472 D c)

@[reducible] noncomputable def ec81416_4995_1_1702 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12582916) ec81416_4995_1_97) :=
  fun (D : Nat) (c : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12582916) ec81416_4995_1_97 (ec81416_4995_1_1250 D c) ec81416_4995_1_1073

@[reducible] noncomputable def ec81416_4995_1_1754 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (D : Nat) (c : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12582916) ec81416_4995_1_207 (ec81416_4995_1_1702 D c)

@[reducible] noncomputable def ec81416_4995_1_2222 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (D : Nat) (c : Real) ↦ ec81416_4995_1_1754 D c

@[reducible] noncomputable def ec81416_4995_1_2230 :
    Nat → Real → Real :=
  fun (D : Nat) (c : Real) ↦ ec81416_4995_1_1250 D c

@[reducible] noncomputable def ec81416_4995_1_2235 :
    Real → Real :=
  fun (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false k

@[reducible] noncomputable def ec81416_4995_1_2241 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (nat_lit 1)) :=
  fun (k : Real) ↦ ec81416_4995_1_60 k (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16))

@[reducible] noncomputable def ec81416_4995_1_2245 :
    Nat → Real :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec81416_4995_1_64 i)

@[reducible] noncomputable def ec81416_4995_1_2246 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  fun (k : Real) ↦ ec81416_4995_1_39 k (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

@[reducible] noncomputable def ec81416_4995_1_2251 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 720569961763831888) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 720569961763831888) ec81416_4995_1_53) :=
  fun (k : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 720569961763831888) ec81416_4995_1_53 k ec81416_4995_1_410

@[reducible] noncomputable def ec81416_4995_1_2252 :
    Real → Real :=
  fun (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec81416_4995_1_2228 k)

@[reducible] noncomputable def ec81416_4995_1_2255 :
    Real → Real → Real :=
  fun (c k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec81416_4995_1_2223 c k)

@[reducible] noncomputable def ec81416_4995_1_2261 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) ec81416_4995_1_52) :=
  fun (k : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) ec81416_4995_1_52 k ec81416_4995_1_447

@[reducible] noncomputable def ec81416_4995_1_2265 :
    Nat → Real :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec81416_4995_1_2237 i)

@[reducible] noncomputable def ec81416_4995_1_2269 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) (nat_lit 1)) :=
  fun (k : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24) (nat_lit 1) k (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 24))

@[reducible] noncomputable def ec81416_4995_1_2272 :
    Nat → Real :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec81416_4995_1_2245 i)

@[reducible] noncomputable def ec81416_4995_1_2276 :
    Nat → Real → Real :=
  fun (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec81416_4995_1_2259 i k)

@[reducible] noncomputable def ec81416_4995_1_2277 :
    Nat → Real :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec81416_4995_1_2253 i)

@[reducible] noncomputable def ec81416_4995_1_2279 :
    Nat → Real :=
  fun (i : Nat) ↦ ec81416_4995_1_1181 (ec81416_4995_1_2265 i)

@[reducible] noncomputable def ec81416_4995_1_2281 :
    Nat → Real :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec81416_4995_1_2256 i)

@[reducible] noncomputable def ec81416_4995_1_2282 :
    Real → Real :=
  fun (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec81416_4995_1_2252 k)

@[reducible] noncomputable def ec81416_4995_1_2290 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 720569961786114068) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 720569961786114068) ec81416_4995_1_67) :=
  fun (i : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 720569961786114068) ec81416_4995_1_67 (ec81416_4995_1_2245 i) ec81416_4995_1_518

@[reducible] noncomputable def ec81416_4995_1_2292 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4) (nat_lit 1)) :=
  fun (c k : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4) (nat_lit 1) (ec81416_4995_1_2223 c k) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4))

@[reducible] noncomputable def ec81416_4995_1_2295 :
    Nat → Real :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec81416_4995_1_2265 i)

@[reducible] noncomputable def ec81416_4995_1_2297 :
    Nat → Real :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec81416_4995_1_2273 i)

@[reducible] noncomputable def ec81416_4995_1_2298 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  fun (k : Real) ↦ ec81416_4995_1_39 (ec81416_4995_1_2252 k) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

@[reducible] noncomputable def ec81416_4995_1_2299 :
    Nat → Real :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec81416_4995_1_2272 i)

@[reducible] noncomputable def ec81416_4995_1_2302 :
    Nat → Real :=
  fun (i : Nat) ↦ ec81416_4995_1_1181 (ec81416_4995_1_2281 i)

@[reducible] noncomputable def ec81416_4995_1_2303 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8) ec81416_4995_1_127 (ec81416_4995_1_2261 k)

@[reducible] noncomputable def ec81416_4995_1_2307 :
    Nat → Real :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec81416_4995_1_2278 i)

@[reducible] noncomputable def ec81416_4995_1_2310 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5497512525864) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5497512525864) ec81416_4995_1_35) :=
  fun (i : Nat) ↦ ec81416_4995_1_101 (ec81416_4995_1_2281 i) ec81416_4995_1_444

@[reducible] noncomputable def ec81416_4995_1_2311 :
    Nat → Real :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec81416_4995_1_2279 i)

@[reducible] noncomputable def ec81416_4995_1_2312 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec81416_4995_1_12) :=
  fun (i : Nat) (k : Real) ↦ ec81416_4995_1_103 (ec81416_4995_1_2245 i) (ec81416_4995_1_2246 k)

@[reducible] noncomputable def ec81416_4995_1_2314 :
    Nat → Real :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec81416_4995_1_2281 i)

@[reducible] noncomputable def ec81416_4995_1_2317 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 720569961763831848) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 720569961763831848) ec81416_4995_1_31) :=
  fun (i : Nat) (k : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 720569961763831848) ec81416_4995_1_31 (ec81416_4995_1_2259 i k) ec81416_4995_1_521

@[reducible] noncomputable def ec81416_4995_1_2321 :
    Nat → Real → Real :=
  fun (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec81416_4995_1_2274 i k)

@[reducible] noncomputable def ec81416_4995_1_2322 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec81416_4995_1_28) :=
  fun (i : Nat) (k : Real) ↦ ec81416_4995_1_123 (ec81416_4995_1_2245 i) (ec81416_4995_1_2241 k)

@[reducible] noncomputable def ec81416_4995_1_2325 :
    Nat → Real → Real :=
  fun (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec81416_4995_1_2286 i k)

@[reducible] noncomputable def ec81416_4995_1_2327 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  fun (i : Nat) ↦ ec81416_4995_1_39 (ec81416_4995_1_2279 i) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

@[reducible] noncomputable def ec81416_4995_1_2330 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10995025051688) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10995025051688) ec81416_4995_1_65) :=
  fun (i : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 10995025051688) ec81416_4995_1_65 (ec81416_4995_1_2272 i) ec81416_4995_1_448

@[reducible] noncomputable def ec81416_4995_1_2333 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5497512525864) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5497512525864) ec81416_4995_1_35) :=
  fun (i : Nat) ↦ ec81416_4995_1_101 (ec81416_4995_1_2297 i) ec81416_4995_1_444

@[reducible] noncomputable def ec81416_4995_1_2334 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (nat_lit 1)) :=
  fun (i : Nat) ↦ ec81416_4995_1_60 (ec81416_4995_1_2278 i) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16))

@[reducible] noncomputable def ec81416_4995_1_2335 :
    Nat → Real :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec81416_4995_1_2302 i)

@[reducible] noncomputable def ec81416_4995_1_2336 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  fun (i : Nat) ↦ ec81416_4995_1_39 (ec81416_4995_1_2281 i) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

@[reducible] noncomputable def ec81416_4995_1_2338 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (c k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4) ec81416_4995_1_85 (ec81416_4995_1_2292 c k)

@[reducible] noncomputable def ec81416_4995_1_2340 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2535301200161310898501254644004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2535301200161310898501254644004) ec81416_4995_1_16) :=
  fun (i : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2535301200161310898501254644004) ec81416_4995_1_16 (ec81416_4995_1_2281 i) ec81416_4995_1_412

@[reducible] noncomputable def ec81416_4995_1_2341 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 19652296647915885970666037048) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19652296647915885970666037048) ec81416_4995_1_36) :=
  fun (i : Nat) (k : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 19652296647915885970666037048) ec81416_4995_1_36 (ec81416_4995_1_2276 i k) ec81416_4995_1_474

@[reducible] noncomputable def ec81416_4995_1_2342 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1267650599933081496660954054948) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1267650599933081496660954054948) ec81416_4995_1_26) :=
  fun (i : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1267650599933081496660954054948) ec81416_4995_1_26 (ec81416_4995_1_2281 i) ec81416_4995_1_502

@[reducible] noncomputable def ec81416_4995_1_2343 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4835703278458516699349008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278458516699349008) ec81416_4995_1_18) :=
  fun (i : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4835703278458516699349008) ec81416_4995_1_18 (ec81416_4995_1_2278 i) ec81416_4995_1_517

@[reducible] noncomputable def ec81416_4995_1_2345 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7378697629483820650400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7378697629483820650400) ec81416_4995_1_131) :=
  fun (i : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7378697629483820650400) ec81416_4995_1_131 (ec81416_4995_1_2281 i) ec81416_4995_1_1111

@[reducible] noncomputable def ec81416_4995_1_2346 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10995025051708) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10995025051708) ec81416_4995_1_30) :=
  fun (i : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 10995025051708) ec81416_4995_1_30 (ec81416_4995_1_2279 i) ec81416_4995_1_421

@[reducible] noncomputable def ec81416_4995_1_2347 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 37138193799863778771085556760) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 37138193799863778771085556760) ec81416_4995_1_46) :=
  fun (i : Nat) (k : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 37138193799863778771085556760) ec81416_4995_1_46 (ec81416_4995_1_2276 i k) ec81416_4995_1_461

@[reducible] noncomputable def ec81416_4995_1_2348 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5497512525884) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5497512525884) ec81416_4995_1_49) :=
  fun (i : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5497512525884) ec81416_4995_1_49 (ec81416_4995_1_2281 i) ec81416_4995_1_505

@[reducible] noncomputable def ec81416_4995_1_2350 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1475739525896764129364) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1475739525896764129364) ec81416_4995_1_21) :=
  fun (i : Nat) (k : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1475739525896764129364) ec81416_4995_1_21 (ec81416_4995_1_2276 i k) ec81416_4995_1_496

@[reducible] noncomputable def ec81416_4995_1_2351 :
    Real → Nat → Real → Real :=
  fun (c : Real) (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec81416_4995_1_2316 c i k)

@[reducible] noncomputable def ec81416_4995_1_2352 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7378697629483820652800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7378697629483820652800) ec81416_4995_1_98) :=
  fun (i : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7378697629483820652800) ec81416_4995_1_98 (ec81416_4995_1_2281 i) ec81416_4995_1_1102

@[reducible] noncomputable def ec81416_4995_1_2353 :
    Nat → Real → Real :=
  fun (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec81416_4995_1_2321 i k)

@[reducible] noncomputable def ec81416_4995_1_2356 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 46468086191437308910507520) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 46468086191437308910507520) (nat_lit 1)) :=
  fun (i : Nat) (k : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 46468086191437308910507520) (nat_lit 1) (ec81416_4995_1_2276 i k) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 46468086191437308910507520))

@[reducible] noncomputable def ec81416_4995_1_2357 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec81416_4995_1_12) :=
  fun (k : Real) ↦ ec81416_4995_1_103 (ec81416_4995_1_2235 k) (ec81416_4995_1_2298 k)

@[reducible] noncomputable def ec81416_4995_1_2358 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 720569961763831888) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 720569961763831888) ec81416_4995_1_113) :=
  fun (i : Nat) (k : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 720569961763831888) ec81416_4995_1_113 (ec81416_4995_1_2245 i) (ec81416_4995_1_2251 k)

@[reducible] noncomputable def ec81416_4995_1_2359 :
    Real → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  fun (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_39 (ec81416_4995_1_2316 c i k) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

@[reducible] noncomputable def ec81416_4995_1_2360 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 224) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 224) (nat_lit 1)) :=
  fun (i : Nat) (k : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 224) (nat_lit 1) (ec81416_4995_1_2276 i k) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 224))

@[reducible] noncomputable def ec81416_4995_1_2361 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 96) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 96) (nat_lit 1)) :=
  fun (i : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 96) (nat_lit 1) (ec81416_4995_1_2281 i) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 96))

@[reducible] noncomputable def ec81416_4995_1_2363 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 720569961763831848) ec81416_4995_1_104 (ec81416_4995_1_2317 i k)

@[reducible] noncomputable def ec81416_4995_1_2365 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 348274528111636334567940) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 348274528111636334567940) (nat_lit 1)) :=
  fun (i : Nat) (k : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 348274528111636334567940) (nat_lit 1) (ec81416_4995_1_2276 i k) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 348274528111636334567940))

@[reducible] noncomputable def ec81416_4995_1_2367 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 84) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 84) (nat_lit 1)) :=
  fun (i : Nat) (k : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 84) (nat_lit 1) (ec81416_4995_1_2276 i k) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 84))

@[reducible] noncomputable def ec81416_4995_1_2369 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83888720) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83888720) ec81416_4995_1_242) :=
  fun (i : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 83888720) ec81416_4995_1_242 (ec81416_4995_1_2299 i) ec81416_4995_1_1362

@[reducible] noncomputable def ec81416_4995_1_2375 :
    Nat → Nat → Real → Real :=
  fun (D i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec81416_4995_1_2329 D i k)

@[reducible] noncomputable def ec81416_4995_1_2378 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) ec81416_4995_1_59) :=
  fun (i : Nat) (k : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24) ec81416_4995_1_59 (ec81416_4995_1_2245 i) (ec81416_4995_1_2269 k)

@[reducible] noncomputable def ec81416_4995_1_2379 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1475739525896764129284) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1475739525896764129284) ec81416_4995_1_87) :=
  fun (i : Nat) (k : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1475739525896764129284) ec81416_4995_1_87 (ec81416_4995_1_2321 i k) ec81416_4995_1_413

@[reducible] noncomputable def ec81416_4995_1_2380 :
    Nat → Nat → Real → Real :=
  fun (D i : Nat) (k : Real) ↦ ec81416_4995_1_192 (ec81416_4995_1_91 D) (ec81416_4995_1_2325 i k)

@[reducible] noncomputable def ec81416_4995_1_2381 :
    Real → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 309475269940474150144441240) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 309475269940474150144441240) ec81416_4995_1_54) :=
  fun (c : Real) (i : Nat) (k : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 309475269940474150144441240) ec81416_4995_1_54 (ec81416_4995_1_2316 c i k) ec81416_4995_1_522

@[reducible] noncomputable def ec81416_4995_1_2383 :
    Nat → Real → Real :=
  fun (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec81416_4995_1_2353 i k)

@[reducible] noncomputable def ec81416_4995_1_2386 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83886132) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83886132) ec81416_4995_1_58) :=
  fun (i : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 83886132) ec81416_4995_1_58 (ec81416_4995_1_2311 i) ec81416_4995_1_457

@[reducible] noncomputable def ec81416_4995_1_2388 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83886200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83886200) ec81416_4995_1_11) :=
  fun (i : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 83886200) ec81416_4995_1_11 (ec81416_4995_1_2311 i) ec81416_4995_1_476

@[reducible] noncomputable def ec81416_4995_1_2391 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (k : Real) ↦ ec81416_4995_1_239 (ec81416_4995_1_2357 k)

@[reducible] noncomputable def ec81416_4995_1_2392 :
    Real → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1267650599933081496592238772516) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1267650599933081496592238772516) ec81416_4995_1_55) :=
  fun (c : Real) (i : Nat) (k : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1267650599933081496592238772516) ec81416_4995_1_55 (ec81416_4995_1_2316 c i k) ec81416_4995_1_497

@[reducible] noncomputable def ec81416_4995_1_2395 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2748778545172) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2748778545172) ec81416_4995_1_71) :=
  fun (i : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2748778545172) ec81416_4995_1_71 (ec81416_4995_1_2335 i) ec81416_4995_1_439

@[reducible] noncomputable def ec81416_4995_1_2398 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 37138193799863778771085556760) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 37138193799863778771085556760) ec81416_4995_1_150) :=
  fun (i : Nat) (k : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 37138193799863778771085556760) ec81416_4995_1_150 ec81416_4995_1_763 (ec81416_4995_1_2347 i k)

@[reducible] noncomputable def ec81416_4995_1_2400 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 838861720) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 838861720) (nat_lit 1)) :=
  fun (i : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 838861720) (nat_lit 1) (ec81416_4995_1_2335 i) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 838861720))

@[reducible] noncomputable def ec81416_4995_1_2402 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 419443320) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 419443320) (nat_lit 1)) :=
  fun (i : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 419443320) (nat_lit 1) (ec81416_4995_1_2335 i) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 419443320))

@[reducible] noncomputable def ec81416_4995_1_2406 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 329848979468800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 329848979468800) ec81416_4995_1_37) :=
  fun (i : Nat) (k : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 329848979468800) ec81416_4995_1_37 (ec81416_4995_1_2353 i k) ec81416_4995_1_441

@[reducible] noncomputable def ec81416_4995_1_2408 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec81416_4995_1_112) :=
  fun (i : Nat) (k : Real) ↦ ec81416_4995_1_193 (ec81416_4995_1_2259 i k) (ec81416_4995_1_2322 i k)

@[reducible] noncomputable def ec81416_4995_1_2409 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec81416_4995_1_105) :=
  fun (i : Nat) (k : Real) ↦ ec81416_4995_1_243 (ec81416_4995_1_2259 i k) (ec81416_4995_1_2312 i k)

@[reducible] noncomputable def ec81416_4995_1_2411 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 19652296647915885970666037048) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19652296647915885970666037048) ec81416_4995_1_110) :=
  fun (i : Nat) (k : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 19652296647915885970666037048) ec81416_4995_1_110 ec81416_4995_1_763 (ec81416_4995_1_2341 i k)

@[reducible] noncomputable def ec81416_4995_1_2413 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 65969774922240) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 65969774922240) ec81416_4995_1_51) :=
  fun (i : Nat) (k : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 65969774922240) ec81416_4995_1_51 (ec81416_4995_1_2353 i k) ec81416_4995_1_487

@[reducible] noncomputable def ec81416_4995_1_2414 :
    Nat → Nat → Real → Real :=
  fun (D i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec81416_4995_1_2380 D i k)

@[reducible] noncomputable def ec81416_4995_1_2417 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 83888720) ec81416_4995_1_357 (ec81416_4995_1_2369 i)

@[reducible] noncomputable def ec81416_4995_1_2418 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 329849196485456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 329849196485456) ec81416_4995_1_3) :=
  fun (i : Nat) (k : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 329849196485456) ec81416_4995_1_3 (ec81416_4995_1_2353 i k) ec81416_4995_1_411

@[reducible] noncomputable def ec81416_4995_1_2420 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 46468086191437308910507520) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 46468086191437308910507520) ec81416_4995_1_14) :=
  fun (i : Nat) (k : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 46468086191437308910507520) ec81416_4995_1_14 ec81416_4995_1_153 (ec81416_4995_1_2356 i k)

@[reducible] noncomputable def ec81416_4995_1_2424 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1475739525896764129284) ec81416_4995_1_124 (ec81416_4995_1_2379 i k)

@[reducible] noncomputable def ec81416_4995_1_2425 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 224) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 224) ec81416_4995_1_27) :=
  fun (i : Nat) (k : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 224) ec81416_4995_1_27 ec81416_4995_1_273 (ec81416_4995_1_2360 i k)

@[reducible] noncomputable def ec81416_4995_1_2429 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (i : Nat) (k : Real) ↦ ec81416_4995_1_321 (ec81416_4995_1_2409 i k)

@[reducible] noncomputable def ec81416_4995_1_2433 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 348274528111636334567940) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 348274528111636334567940) ec81416_4995_1_73) :=
  fun (i : Nat) (k : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 348274528111636334567940) ec81416_4995_1_73 ec81416_4995_1_153 (ec81416_4995_1_2365 i k)

@[reducible] noncomputable def ec81416_4995_1_2438 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 264) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 264) (nat_lit 1)) :=
  fun (i : Nat) (k : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 264) (nat_lit 1) (ec81416_4995_1_2353 i k) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 264))

@[reducible] noncomputable def ec81416_4995_1_2440 :
    Real → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec81416_4995_1_12) :=
  fun (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_103 (ec81416_4995_1_2223 c k) (ec81416_4995_1_2359 c i k)

@[reducible] noncomputable def ec81416_4995_1_2443 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 720569961786114068) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 720569961786114068) ec81416_4995_1_100) :=
  fun (i : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 720569961786114068) ec81416_4995_1_100 (ec81416_4995_1_2272 i) (ec81416_4995_1_2290 i)

@[reducible] noncomputable def ec81416_4995_1_2448 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec81416_4995_1_12) :=
  fun (i : Nat) ↦ ec81416_4995_1_103 (ec81416_4995_1_2265 i) (ec81416_4995_1_2327 i)

@[reducible] noncomputable def ec81416_4995_1_2451 :
    Nat → Nat → Real → Real :=
  fun (D i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec81416_4995_1_2399 D i k)

@[reducible] noncomputable def ec81416_4995_1_2452 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83886200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83886200) ec81416_4995_1_99) :=
  fun (i : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 83886200) ec81416_4995_1_99 ec81416_4995_1_90 (ec81416_4995_1_2388 i)

@[reducible] noncomputable def ec81416_4995_1_2454 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec81416_4995_1_188 (ec81416_4995_1_2408 i k)

@[reducible] noncomputable def ec81416_4995_1_2457 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (i : Nat) ↦ ec81416_4995_1_239 (ec81416_4995_1_2448 i)

@[reducible] noncomputable def ec81416_4995_1_2458 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5497512525864) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5497512525864) ec81416_4995_1_126) :=
  fun (i : Nat) ↦ ec81416_4995_1_202 (ec81416_4995_1_2297 i) (ec81416_4995_1_2310 i)

@[reducible] noncomputable def ec81416_4995_1_2460 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5497512525864) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5497512525864) ec81416_4995_1_126) :=
  fun (i : Nat) ↦ ec81416_4995_1_202 (ec81416_4995_1_2279 i) (ec81416_4995_1_2333 i)

@[reducible] noncomputable def ec81416_4995_1_2466 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (i : Nat) ↦ ec81416_4995_1_344 (ec81416_4995_1_2460 i)

@[reducible] noncomputable def ec81416_4995_1_2468 :
    Nat → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83886280) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83886280) ec81416_4995_1_7) :=
  fun (D i : Nat) (k : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 83886280) ec81416_4995_1_7 (ec81416_4995_1_2414 D i k) ec81416_4995_1_466

@[reducible] noncomputable def ec81416_4995_1_2470 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 838861720) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 838861720) ec81416_4995_1_29) :=
  fun (i : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 838861720) ec81416_4995_1_29 ec81416_4995_1_153 (ec81416_4995_1_2400 i)

@[reducible] noncomputable def ec81416_4995_1_2473 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 329849196485456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 329849196485456) ec81416_4995_1_108) :=
  fun (i : Nat) (k : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 329849196485456) ec81416_4995_1_108 ec81416_4995_1_741 (ec81416_4995_1_2418 i k)

@[reducible] noncomputable def ec81416_4995_1_2474 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 419443320) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 419443320) ec81416_4995_1_24) :=
  fun (i : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 419443320) ec81416_4995_1_24 ec81416_4995_1_153 (ec81416_4995_1_2402 i)

@[reducible] noncomputable def ec81416_4995_1_2475 :
    Nat → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 838886360) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 838886360) ec81416_4995_1_140) :=
  fun (D i : Nat) (k : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 838886360) ec81416_4995_1_140 (ec81416_4995_1_2414 D i k) ec81416_4995_1_829

@[reducible] noncomputable def ec81416_4995_1_2476 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (i : Nat) ↦ ec81416_4995_1_344 (ec81416_4995_1_2458 i)

@[reducible] noncomputable def ec81416_4995_1_2480 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec81416_4995_1_12) :=
  fun (i : Nat) ↦ ec81416_4995_1_103 (ec81416_4995_1_2302 i) (ec81416_4995_1_2336 i)

@[reducible] noncomputable def ec81416_4995_1_2482 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10995025051688) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10995025051688) ec81416_4995_1_106) :=
  fun (i : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 10995025051688) ec81416_4995_1_106 (ec81416_4995_1_2265 i) (ec81416_4995_1_2330 i)

@[reducible] noncomputable def ec81416_4995_1_2487 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 720569961763831888) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 720569961763831888) ec81416_4995_1_181) :=
  fun (i : Nat) (k : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 720569961763831888) ec81416_4995_1_181 (ec81416_4995_1_2259 i k) (ec81416_4995_1_2358 i k)

@[reducible] noncomputable def ec81416_4995_1_2493 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (i : Nat) ↦ ec81416_4995_1_239 (ec81416_4995_1_2480 i)

@[reducible] noncomputable def ec81416_4995_1_2494 :
    Real → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec81416_4995_1_28) :=
  fun (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_123 (ec81416_4995_1_2316 c i k) (ec81416_4995_1_2334 i)

@[reducible] noncomputable def ec81416_4995_1_2495 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 348274528111636334567940) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 348274528111636334567940) ec81416_4995_1_139) :=
  fun (i : Nat) (k : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 348274528111636334567940) ec81416_4995_1_139 ec81416_4995_1_763 (ec81416_4995_1_2433 i k)

@[reducible] noncomputable def ec81416_4995_1_2496 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 224) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 224) ec81416_4995_1_125) :=
  fun (i : Nat) (k : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 224) ec81416_4995_1_125 ec81416_4995_1_763 (ec81416_4995_1_2425 i k)

@[reducible] noncomputable def ec81416_4995_1_2498 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10995025051708) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10995025051708) ec81416_4995_1_136) :=
  fun (i : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 10995025051708) ec81416_4995_1_136 (ec81416_4995_1_2265 i) (ec81416_4995_1_2346 i)

@[reducible] noncomputable def ec81416_4995_1_2500 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 720569961786114068) ec81416_4995_1_194 (ec81416_4995_1_2443 i)

@[reducible] noncomputable def ec81416_4995_1_2504 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 264) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 264) ec81416_4995_1_42) :=
  fun (i : Nat) (k : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 264) ec81416_4995_1_42 ec81416_4995_1_273 (ec81416_4995_1_2438 i k)

@[reducible] noncomputable def ec81416_4995_1_2505 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) ec81416_4995_1_141) :=
  fun (i : Nat) (k : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24) ec81416_4995_1_141 (ec81416_4995_1_2259 i k) (ec81416_4995_1_2378 i k)

@[reducible] noncomputable def ec81416_4995_1_2511 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 10995025051688) ec81416_4995_1_187 (ec81416_4995_1_2482 i)

@[reducible] noncomputable def ec81416_4995_1_2512 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5497512525884) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5497512525884) ec81416_4995_1_122) :=
  fun (i : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5497512525884) ec81416_4995_1_122 (ec81416_4995_1_2302 i) (ec81416_4995_1_2348 i)

@[reducible] noncomputable def ec81416_4995_1_2515 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7378697629483820652800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7378697629483820652800) ec81416_4995_1_179) :=
  fun (i : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7378697629483820652800) ec81416_4995_1_179 (ec81416_4995_1_2297 i) (ec81416_4995_1_2352 i)

@[reducible] noncomputable def ec81416_4995_1_2516 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7378697629483820650400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7378697629483820650400) ec81416_4995_1_212) :=
  fun (i : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7378697629483820650400) ec81416_4995_1_212 (ec81416_4995_1_2297 i) (ec81416_4995_1_2345 i)

@[reducible] noncomputable def ec81416_4995_1_2518 :
    Real → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec81416_4995_1_105) :=
  fun (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_243 (ec81416_4995_1_2253 i) (ec81416_4995_1_2440 c i k)

@[reducible] noncomputable def ec81416_4995_1_2529 :
    Real → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_321 (ec81416_4995_1_2518 c i k)

@[reducible] noncomputable def ec81416_4995_1_2531 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 10995025051708) ec81416_4995_1_190 (ec81416_4995_1_2498 i)

@[reducible] noncomputable def ec81416_4995_1_2532 :
    Real → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1267650599933081496660954054948) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1267650599933081496660954054948) ec81416_4995_1_132) :=
  fun (c : Real) (i : Nat) (k : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1267650599933081496660954054948) ec81416_4995_1_132 (ec81416_4995_1_2316 c i k) (ec81416_4995_1_2342 i)

@[reducible] noncomputable def ec81416_4995_1_2534 :
    Nat → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83886280) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83886280) ec81416_4995_1_145) :=
  fun (D i : Nat) (k : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 83886280) ec81416_4995_1_145 ec81416_4995_1_763 (ec81416_4995_1_2468 D i k)

@[reducible] noncomputable def ec81416_4995_1_2536 :
    Real → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2535301200161310898501254644004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2535301200161310898501254644004) ec81416_4995_1_135) :=
  fun (c : Real) (i : Nat) (k : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2535301200161310898501254644004) ec81416_4995_1_135 (ec81416_4995_1_2316 c i k) (ec81416_4995_1_2340 i)

@[reducible] noncomputable def ec81416_4995_1_2538 :
    Nat → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 838886360) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 838886360) ec81416_4995_1_191) :=
  fun (D i : Nat) (k : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 838886360) ec81416_4995_1_191 ec81416_4995_1_763 (ec81416_4995_1_2475 D i k)

@[reducible] noncomputable def ec81416_4995_1_2539 :
    Real → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4835703278458516699349008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278458516699349008) ec81416_4995_1_95) :=
  fun (c : Real) (i : Nat) (k : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4835703278458516699349008) ec81416_4995_1_95 (ec81416_4995_1_2316 c i k) (ec81416_4995_1_2343 i)

@[reducible] noncomputable def ec81416_4995_1_2540 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1475739525896764129364) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1475739525896764129364) ec81416_4995_1_121) :=
  fun (i : Nat) (k : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1475739525896764129364) ec81416_4995_1_121 (ec81416_4995_1_2321 i k) (ec81416_4995_1_2350 i k)

@[reducible] noncomputable def ec81416_4995_1_2542 :
    Real → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1267650599933081496592238772516) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1267650599933081496592238772516) ec81416_4995_1_114) :=
  fun (c : Real) (i : Nat) (k : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1267650599933081496592238772516) ec81416_4995_1_114 (ec81416_4995_1_2281 i) (ec81416_4995_1_2392 c i k)

@[reducible] noncomputable def ec81416_4995_1_2545 :
    Real → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 309475269940474150144441240) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 309475269940474150144441240) ec81416_4995_1_119) :=
  fun (c : Real) (i : Nat) (k : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 309475269940474150144441240) ec81416_4995_1_119 (ec81416_4995_1_2281 i) (ec81416_4995_1_2381 c i k)

@[reducible] noncomputable def ec81416_4995_1_2546 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 419443320) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 419443320) ec81416_4995_1_137) :=
  fun (i : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 419443320) ec81416_4995_1_137 ec81416_4995_1_273 (ec81416_4995_1_2474 i)

@[reducible] noncomputable def ec81416_4995_1_2547 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 720569961763831888) ec81416_4995_1_343 (ec81416_4995_1_2487 i k)

@[reducible] noncomputable def ec81416_4995_1_2548 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 224) ec81416_4995_1_199 (ec81416_4995_1_2496 i k)

@[reducible] noncomputable def ec81416_4995_1_2553 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 264) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 264) ec81416_4995_1_138) :=
  fun (i : Nat) (k : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 264) ec81416_4995_1_138 ec81416_4995_1_763 (ec81416_4995_1_2504 i k)

@[reducible] noncomputable def ec81416_4995_1_2561 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 84) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 84) ec81416_4995_1_20) :=
  fun (i : Nat) (k : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 84) ec81416_4995_1_20 (ec81416_4995_1_2321 i k) (ec81416_4995_1_2367 i k)

@[reducible] noncomputable def ec81416_4995_1_2562 :
    Real → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec81416_4995_1_112) :=
  fun (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_193 (ec81416_4995_1_2223 c k) (ec81416_4995_1_2494 c i k)

@[reducible] noncomputable def ec81416_4995_1_2569 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 46468086191437308910507520) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 46468086191437308910507520) ec81416_4995_1_142) :=
  fun (i : Nat) (k : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 46468086191437308910507520) ec81416_4995_1_142 (ec81416_4995_1_2252 k) (ec81416_4995_1_2420 i k)

@[reducible] noncomputable def ec81416_4995_1_2570 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 24) ec81416_4995_1_238 (ec81416_4995_1_2505 i k)

@[reducible] noncomputable def ec81416_4995_1_2577 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 19652296647915885970666037048) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19652296647915885970666037048) ec81416_4995_1_228) :=
  fun (i : Nat) (k : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 19652296647915885970666037048) ec81416_4995_1_228 (ec81416_4995_1_2281 i) (ec81416_4995_1_2411 i k)

@[reducible] noncomputable def ec81416_4995_1_2578 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5497512525884) ec81416_4995_1_224 (ec81416_4995_1_2512 i)

@[reducible] noncomputable def ec81416_4995_1_2579 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83886132) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83886132) ec81416_4995_1_133) :=
  fun (i : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 83886132) ec81416_4995_1_133 (ec81416_4995_1_2314 i) (ec81416_4995_1_2386 i)

@[reducible] noncomputable def ec81416_4995_1_2584 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2748778545172) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2748778545172) ec81416_4995_1_117) :=
  fun (i : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2748778545172) ec81416_4995_1_117 (ec81416_4995_1_2302 i) (ec81416_4995_1_2395 i)

@[reducible] noncomputable def ec81416_4995_1_2586 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 37138193799863778771085556760) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 37138193799863778771085556760) ec81416_4995_1_189) :=
  fun (i : Nat) (k : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 37138193799863778771085556760) ec81416_4995_1_189 (ec81416_4995_1_2281 i) (ec81416_4995_1_2398 i k)

@[reducible] noncomputable def ec81416_4995_1_2594 :
    Nat → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (D i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 838886360) ec81416_4995_1_370 (ec81416_4995_1_2538 D i k)

@[reducible] noncomputable def ec81416_4995_1_2597 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1475739525896764129364) ec81416_4995_1_211 (ec81416_4995_1_2540 i k)

@[reducible] noncomputable def ec81416_4995_1_2601 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 264) ec81416_4995_1_226 (ec81416_4995_1_2553 i k)

@[reducible] noncomputable def ec81416_4995_1_2608 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 419443320) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 419443320) ec81416_4995_1_186) :=
  fun (i : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 419443320) ec81416_4995_1_186 ec81416_4995_1_763 (ec81416_4995_1_2546 i)

@[reducible] noncomputable def ec81416_4995_1_2614 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 84) ec81416_4995_1_120 (ec81416_4995_1_2561 i k)

@[reducible] noncomputable def ec81416_4995_1_2617 :
    Nat → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 96) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 96) ec81416_4995_1_32) :=
  fun (D i : Nat) (k : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 96) ec81416_4995_1_32 (ec81416_4995_1_2375 D i k) (ec81416_4995_1_2361 i)

@[reducible] noncomputable def ec81416_4995_1_2620 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83886200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83886200) ec81416_4995_1_237) :=
  fun (i : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 83886200) ec81416_4995_1_237 (ec81416_4995_1_2295 i) (ec81416_4995_1_2452 i)

@[reducible] noncomputable def ec81416_4995_1_2621 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 83886132) ec81416_4995_1_198 (ec81416_4995_1_2579 i)

@[reducible] noncomputable def ec81416_4995_1_2623 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 46468086191437308910507520) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 46468086191437308910507520) ec81416_4995_1_210) :=
  fun (i : Nat) (k : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 46468086191437308910507520) ec81416_4995_1_210 ec81416_4995_1_763 (ec81416_4995_1_2569 i k)

@[reducible] noncomputable def ec81416_4995_1_2627 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2748778545172) ec81416_4995_1_209 (ec81416_4995_1_2584 i)

@[reducible] noncomputable def ec81416_4995_1_2642 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 348274528111636334567940) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 348274528111636334567940) ec81416_4995_1_235) :=
  fun (i : Nat) (k : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 348274528111636334567940) ec81416_4995_1_235 (ec81416_4995_1_2281 i) (ec81416_4995_1_2495 i k)

@[reducible] noncomputable def ec81416_4995_1_2645 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 419443320) ec81416_4995_1_371 (ec81416_4995_1_2608 i)

@[reducible] noncomputable def ec81416_4995_1_2647 :
    Nat → Real → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 19652296647915885970666037048) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19652296647915885970666037048) ec81416_4995_1_314) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 19652296647915885970666037048) ec81416_4995_1_314 (ec81416_4995_1_2230 D c) (ec81416_4995_1_2577 i k)

@[reducible] noncomputable def ec81416_4995_1_2655 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 838861720) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 838861720) ec81416_4995_1_149) :=
  fun (i : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 838861720) ec81416_4995_1_149 (ec81416_4995_1_2314 i) (ec81416_4995_1_2470 i)

@[reducible] noncomputable def ec81416_4995_1_2656 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 83886200) ec81416_4995_1_325 (ec81416_4995_1_2620 i)

@[reducible] noncomputable def ec81416_4995_1_2658 :
    Nat → Real → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 37138193799863778771085556760) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 37138193799863778771085556760) ec81416_4995_1_386) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 37138193799863778771085556760) ec81416_4995_1_386 (ec81416_4995_1_2230 D c) (ec81416_4995_1_2586 i k)

@[reducible] noncomputable def ec81416_4995_1_2663 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7378697629483820650400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7378697629483820650400) ec81416_4995_1_310) :=
  fun (i : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7378697629483820650400) ec81416_4995_1_310 (ec81416_4995_1_2279 i) (ec81416_4995_1_2516 i)

@[reducible] noncomputable def ec81416_4995_1_2668 :
    Real → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec81416_4995_1_188) :=
  fun (c : Real) (i : Nat) (k : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) ec81416_4995_1_188 (ec81416_4995_1_2253 i) (ec81416_4995_1_2562 c i k)

@[reducible] noncomputable def ec81416_4995_1_2669 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7378697629483820652800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7378697629483820652800) ec81416_4995_1_349) :=
  fun (i : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7378697629483820652800) ec81416_4995_1_349 (ec81416_4995_1_2279 i) (ec81416_4995_1_2515 i)

@[reducible] noncomputable def ec81416_4995_1_2670 :
    Nat → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 329848979468800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 329848979468800) ec81416_4995_1_118) :=
  fun (D i : Nat) (k : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 329848979468800) ec81416_4995_1_118 (ec81416_4995_1_2414 D i k) (ec81416_4995_1_2406 i k)

@[reducible] noncomputable def ec81416_4995_1_2671 :
    Nat → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 65969774922240) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 65969774922240) ec81416_4995_1_128) :=
  fun (D i : Nat) (k : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 65969774922240) ec81416_4995_1_128 (ec81416_4995_1_2414 D i k) (ec81416_4995_1_2413 i k)

@[reducible] noncomputable def ec81416_4995_1_2674 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 46468086191437308910507520) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 46468086191437308910507520) ec81416_4995_1_313) :=
  fun (i : Nat) (k : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 46468086191437308910507520) ec81416_4995_1_313 (ec81416_4995_1_2235 k) (ec81416_4995_1_2623 i k)

@[reducible] noncomputable def ec81416_4995_1_2675 :
    Nat → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83886280) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83886280) ec81416_4995_1_217) :=
  fun (D i : Nat) (k : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 83886280) ec81416_4995_1_217 (ec81416_4995_1_2299 i) (ec81416_4995_1_2534 D i k)

@[reducible] noncomputable def ec81416_4995_1_2676 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 838861720) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 838861720) ec81416_4995_1_180) :=
  fun (i : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 838861720) ec81416_4995_1_180 ec81416_4995_1_90 (ec81416_4995_1_2655 i)

@[reducible] noncomputable def ec81416_4995_1_2677 :
    Real → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (c : Real) (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec81416_4995_1_320 (ec81416_4995_1_2668 c i k)

@[reducible] noncomputable def ec81416_4995_1_2680 :
    Real → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4835703278458516699349008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278458516699349008) ec81416_4995_1_185) :=
  fun (c : Real) (i : Nat) (k : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4835703278458516699349008) ec81416_4995_1_185 (ec81416_4995_1_2307 i) (ec81416_4995_1_2539 c i k)

@[reducible] noncomputable def ec81416_4995_1_2686 :
    Nat → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 329848979468800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 329848979468800) ec81416_4995_1_184) :=
  fun (D i : Nat) (k : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 329848979468800) ec81416_4995_1_184 ec81416_4995_1_741 (ec81416_4995_1_2670 D i k)

@[reducible] noncomputable def ec81416_4995_1_2688 :
    Nat → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 65969774922240) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 65969774922240) ec81416_4995_1_203) :=
  fun (D i : Nat) (k : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 65969774922240) ec81416_4995_1_203 ec81416_4995_1_741 (ec81416_4995_1_2671 D i k)

@[reducible] noncomputable def ec81416_4995_1_2690 :
    Nat → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 329849196485456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 329849196485456) ec81416_4995_1_222) :=
  fun (D i : Nat) (k : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 329849196485456) ec81416_4995_1_222 (ec81416_4995_1_2414 D i k) (ec81416_4995_1_2473 i k)

@[reducible] noncomputable def ec81416_4995_1_2691 :
    Nat → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (D i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 83886280) ec81416_4995_1_317 (ec81416_4995_1_2675 D i k)

@[reducible] noncomputable def ec81416_4995_1_2693 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 838861720) ec81416_4995_1_376 (ec81416_4995_1_2676 i)

@[reducible] noncomputable def ec81416_4995_1_2699 :
    Nat → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 96) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 96) ec81416_4995_1_109) :=
  fun (D i : Nat) (k : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 96) ec81416_4995_1_109 (ec81416_4995_1_2297 i) (ec81416_4995_1_2617 D i k)

@[reducible] noncomputable def ec81416_4995_1_2712 :
    Nat → Real → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1267650599933081496660954054948) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1267650599933081496660954054948) ec81416_4995_1_220) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1267650599933081496660954054948) ec81416_4995_1_220 (ec81416_4995_1_2399 D i k) (ec81416_4995_1_2532 c i k)

@[reducible] noncomputable def ec81416_4995_1_2713 :
    Nat → Real → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2535301200161310898501254644004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2535301200161310898501254644004) ec81416_4995_1_240) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2535301200161310898501254644004) ec81416_4995_1_240 (ec81416_4995_1_2399 D i k) (ec81416_4995_1_2536 c i k)

@[reducible] noncomputable def ec81416_4995_1_2714 :
    Nat → Real → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1267650599933081496592238772516) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1267650599933081496592238772516) ec81416_4995_1_183) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1267650599933081496592238772516) ec81416_4995_1_183 (ec81416_4995_1_2399 D i k) (ec81416_4995_1_2542 c i k)

@[reducible] noncomputable def ec81416_4995_1_2715 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7378697629483820650400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7378697629483820650400) ec81416_4995_1_438) :=
  fun (i : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7378697629483820650400) ec81416_4995_1_438 (ec81416_4995_1_2265 i) (ec81416_4995_1_2663 i)

@[reducible] noncomputable def ec81416_4995_1_2717 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7378697629483820652800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7378697629483820652800) ec81416_4995_1_424) :=
  fun (i : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7378697629483820652800) ec81416_4995_1_424 (ec81416_4995_1_2265 i) (ec81416_4995_1_2669 i)

@[reducible] noncomputable def ec81416_4995_1_2718 :
    Nat → Real → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 309475269940474150144441240) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 309475269940474150144441240) ec81416_4995_1_196) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 309475269940474150144441240) ec81416_4995_1_196 (ec81416_4995_1_2399 D i k) (ec81416_4995_1_2545 c i k)

@[reducible] noncomputable def ec81416_4995_1_2719 :
    Nat → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 329848979468800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 329848979468800) ec81416_4995_1_326) :=
  fun (D i : Nat) (k : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 329848979468800) ec81416_4995_1_326 (ec81416_4995_1_174 D) (ec81416_4995_1_2686 D i k)

@[reducible] noncomputable def ec81416_4995_1_2720 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 348274528111636334567940) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 348274528111636334567940) ec81416_4995_1_298) :=
  fun (i : Nat) (k : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 348274528111636334567940) ec81416_4995_1_298 (ec81416_4995_1_2321 i k) (ec81416_4995_1_2642 i k)

@[reducible] noncomputable def ec81416_4995_1_2721 :
    Nat → Real → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 19652296647915885970666037048) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19652296647915885970666037048) ec81416_4995_1_435) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 19652296647915885970666037048) ec81416_4995_1_435 (ec81416_4995_1_2297 i) (ec81416_4995_1_2647 D c i k)

@[reducible] noncomputable def ec81416_4995_1_2722 :
    Nat → Real → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 37138193799863778771085556760) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 37138193799863778771085556760) ec81416_4995_1_494) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 37138193799863778771085556760) ec81416_4995_1_494 (ec81416_4995_1_2297 i) (ec81416_4995_1_2658 D c i k)

@[reducible] noncomputable def ec81416_4995_1_2723 :
    Nat → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 329849196485456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 329849196485456) ec81416_4995_1_380) :=
  fun (D i : Nat) (k : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 329849196485456) ec81416_4995_1_380 (ec81416_4995_1_174 D) (ec81416_4995_1_2690 D i k)

@[reducible] noncomputable def ec81416_4995_1_2724 :
    Nat → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 65969774922240) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 65969774922240) ec81416_4995_1_299) :=
  fun (D i : Nat) (k : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 65969774922240) ec81416_4995_1_299 (ec81416_4995_1_174 D) (ec81416_4995_1_2688 D i k)

@[reducible] noncomputable def ec81416_4995_1_2726 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 46468086191437308910507520) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 46468086191437308910507520) ec81416_4995_1_471) :=
  fun (i : Nat) (k : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 46468086191437308910507520) ec81416_4995_1_471 (ec81416_4995_1_2281 i) (ec81416_4995_1_2674 i k)

@[reducible] noncomputable def ec81416_4995_1_2730 :
    Real → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4835703278458516699349008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278458516699349008) ec81416_4995_1_328) :=
  fun (c : Real) (i : Nat) (k : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4835703278458516699349008) ec81416_4995_1_328 (ec81416_4995_1_2302 i) (ec81416_4995_1_2680 c i k)

@[reducible] noncomputable def ec81416_4995_1_2731 :
    Nat → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 329848979468800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 329848979468800) ec81416_4995_1_503) :=
  fun (D i : Nat) (k : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 329848979468800) ec81416_4995_1_503 ec81416_4995_1_763 (ec81416_4995_1_2719 D i k)

@[reducible] noncomputable def ec81416_4995_1_2732 :
    Nat → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 329849196485456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 329849196485456) ec81416_4995_1_473) :=
  fun (D i : Nat) (k : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 329849196485456) ec81416_4995_1_473 ec81416_4995_1_763 (ec81416_4995_1_2723 D i k)

@[reducible] noncomputable def ec81416_4995_1_2733 :
    Nat → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 65969774922240) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 65969774922240) ec81416_4995_1_460) :=
  fun (D i : Nat) (k : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 65969774922240) ec81416_4995_1_460 ec81416_4995_1_763 (ec81416_4995_1_2724 D i k)

@[reducible] noncomputable def ec81416_4995_1_2735 :
    Nat → Real → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1267650599933081496660954054948) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1267650599933081496660954054948) ec81416_4995_1_297) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1267650599933081496660954054948) ec81416_4995_1_297 (ec81416_4995_1_2230 D c) (ec81416_4995_1_2712 D c i k)

@[reducible] noncomputable def ec81416_4995_1_2736 :
    Nat → Real → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2535301200161310898501254644004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2535301200161310898501254644004) ec81416_4995_1_375) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2535301200161310898501254644004) ec81416_4995_1_375 (ec81416_4995_1_2230 D c) (ec81416_4995_1_2713 D c i k)

@[reducible] noncomputable def ec81416_4995_1_2737 :
    Nat → Real → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 309475269940474150144441240) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 309475269940474150144441240) ec81416_4995_1_385) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 309475269940474150144441240) ec81416_4995_1_385 (ec81416_4995_1_2230 D c) (ec81416_4995_1_2718 D c i k)

@[reducible] noncomputable def ec81416_4995_1_2738 :
    Nat → Real → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1267650599933081496592238772516) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1267650599933081496592238772516) ec81416_4995_1_389) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1267650599933081496592238772516) ec81416_4995_1_389 (ec81416_4995_1_2230 D c) (ec81416_4995_1_2714 D c i k)

@[reducible] noncomputable def ec81416_4995_1_2741 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7378697629483820652800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7378697629483820652800) ec81416_4995_1_535) :=
  fun (i : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7378697629483820652800) ec81416_4995_1_535 (ec81416_4995_1_2272 i) (ec81416_4995_1_2717 i)

@[reducible] noncomputable def ec81416_4995_1_2743 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7378697629483820650400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7378697629483820650400) ec81416_4995_1_576) :=
  fun (i : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7378697629483820650400) ec81416_4995_1_576 (ec81416_4995_1_2272 i) (ec81416_4995_1_2715 i)

@[reducible] noncomputable def ec81416_4995_1_2746 :
    Real → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4835703278458516699349008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278458516699349008) ec81416_4995_1_481) :=
  fun (c : Real) (i : Nat) (k : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4835703278458516699349008) ec81416_4995_1_481 (ec81416_4995_1_2223 c k) (ec81416_4995_1_2730 c i k)

@[reducible] noncomputable def ec81416_4995_1_2747 :
    Nat → Real → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 19652296647915885970666037048) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19652296647915885970666037048) ec81416_4995_1_561) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 19652296647915885970666037048) ec81416_4995_1_561 (ec81416_4995_1_2279 i) (ec81416_4995_1_2721 D c i k)

@[reducible] noncomputable def ec81416_4995_1_2748 :
    Nat → Real → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 37138193799863778771085556760) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 37138193799863778771085556760) ec81416_4995_1_570) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 37138193799863778771085556760) ec81416_4995_1_570 (ec81416_4995_1_2279 i) (ec81416_4995_1_2722 D c i k)

@[reducible] noncomputable def ec81416_4995_1_2750 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 348274528111636334567940) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 348274528111636334567940) ec81416_4995_1_469) :=
  fun (i : Nat) (k : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 348274528111636334567940) ec81416_4995_1_469 (ec81416_4995_1_2297 i) (ec81416_4995_1_2720 i k)

@[reducible] noncomputable def ec81416_4995_1_2751 :
    Nat → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 96) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 96) ec81416_4995_1_225) :=
  fun (D i : Nat) (k : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 96) ec81416_4995_1_225 (ec81416_4995_1_2380 D i k) (ec81416_4995_1_2699 D i k)

@[reducible] noncomputable def ec81416_4995_1_2753 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 46468086191437308910507520) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 46468086191437308910507520) ec81416_4995_1_575) :=
  fun (i : Nat) (k : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 46468086191437308910507520) ec81416_4995_1_575 (ec81416_4995_1_2321 i k) (ec81416_4995_1_2726 i k)

@[reducible] noncomputable def ec81416_4995_1_2758 :
    Nat → Real → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1267650599933081496660954054948) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1267650599933081496660954054948) ec81416_4995_1_507) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1267650599933081496660954054948) ec81416_4995_1_507 (ec81416_4995_1_2297 i) (ec81416_4995_1_2735 D c i k)

@[reducible] noncomputable def ec81416_4995_1_2760 :
    Nat → Real → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 309475269940474150144441240) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 309475269940474150144441240) ec81416_4995_1_490) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 309475269940474150144441240) ec81416_4995_1_490 (ec81416_4995_1_2297 i) (ec81416_4995_1_2737 D c i k)

@[reducible] noncomputable def ec81416_4995_1_2761 :
    Nat → Real → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1267650599933081496592238772516) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1267650599933081496592238772516) ec81416_4995_1_491) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1267650599933081496592238772516) ec81416_4995_1_491 (ec81416_4995_1_2297 i) (ec81416_4995_1_2738 D c i k)

@[reducible] noncomputable def ec81416_4995_1_2762 :
    Nat → Real → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2535301200161310898501254644004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2535301200161310898501254644004) ec81416_4995_1_458) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2535301200161310898501254644004) ec81416_4995_1_458 (ec81416_4995_1_2297 i) (ec81416_4995_1_2736 D c i k)

@[reducible] noncomputable def ec81416_4995_1_2764 :
    Real → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4835703278458516699349008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278458516699349008) ec81416_4995_1_567) :=
  fun (c : Real) (i : Nat) (k : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4835703278458516699349008) ec81416_4995_1_567 (ec81416_4995_1_2253 i) (ec81416_4995_1_2746 c i k)

@[reducible] noncomputable def ec81416_4995_1_2766 :
    Nat → Real → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 19652296647915885970666037048) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19652296647915885970666037048) ec81416_4995_1_649) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 19652296647915885970666037048) ec81416_4995_1_649 (ec81416_4995_1_2272 i) (ec81416_4995_1_2747 D c i k)

@[reducible] noncomputable def ec81416_4995_1_2767 :
    Nat → Real → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 37138193799863778771085556760) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 37138193799863778771085556760) ec81416_4995_1_637) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 37138193799863778771085556760) ec81416_4995_1_637 (ec81416_4995_1_2272 i) (ec81416_4995_1_2748 D c i k)

@[reducible] noncomputable def ec81416_4995_1_2768 :
    Nat → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 329849196485456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 329849196485456) ec81416_4995_1_597) :=
  fun (D i : Nat) (k : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 329849196485456) ec81416_4995_1_597 (ec81416_4995_1_2383 i k) (ec81416_4995_1_2732 D i k)

@[reducible] noncomputable def ec81416_4995_1_2769 :
    Nat → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 329848979468800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 329848979468800) ec81416_4995_1_540) :=
  fun (D i : Nat) (k : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 329848979468800) ec81416_4995_1_540 (ec81416_4995_1_2383 i k) (ec81416_4995_1_2731 D i k)

@[reducible] noncomputable def ec81416_4995_1_2770 :
    Nat → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 65969774922240) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 65969774922240) ec81416_4995_1_593) :=
  fun (D i : Nat) (k : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 65969774922240) ec81416_4995_1_593 (ec81416_4995_1_2383 i k) (ec81416_4995_1_2733 D i k)

@[reducible] noncomputable def ec81416_4995_1_2771 :
    Real → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (c : Real) (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4835703278458516699349008) ec81416_4995_1_622 (ec81416_4995_1_2764 c i k)

@[reducible] noncomputable def ec81416_4995_1_2777 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 348274528111636334567940) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 348274528111636334567940) ec81416_4995_1_546) :=
  fun (i : Nat) (k : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 348274528111636334567940) ec81416_4995_1_546 (ec81416_4995_1_2279 i) (ec81416_4995_1_2750 i k)

@[reducible] noncomputable def ec81416_4995_1_2779 :
    Nat → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 96) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 96) ec81416_4995_1_332) :=
  fun (D i : Nat) (k : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 96) ec81416_4995_1_332 (ec81416_4995_1_2279 i) (ec81416_4995_1_2751 D i k)

@[reducible] noncomputable def ec81416_4995_1_2786 :
    Real → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7378697629483820652800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7378697629483820652800) ec81416_4995_1_668) :=
  fun (c : Real) (i : Nat) (k : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7378697629483820652800) ec81416_4995_1_668 (ec81416_4995_1_2351 c i k) (ec81416_4995_1_2741 i)

@[reducible] noncomputable def ec81416_4995_1_2788 :
    Real → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7378697629483820650400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7378697629483820650400) ec81416_4995_1_658) :=
  fun (c : Real) (i : Nat) (k : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7378697629483820650400) ec81416_4995_1_658 (ec81416_4995_1_2351 c i k) (ec81416_4995_1_2743 i)

@[reducible] noncomputable def ec81416_4995_1_2792 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 46468086191437308910507520) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 46468086191437308910507520) ec81416_4995_1_645) :=
  fun (i : Nat) (k : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 46468086191437308910507520) ec81416_4995_1_645 (ec81416_4995_1_2297 i) (ec81416_4995_1_2753 i k)

@[reducible] noncomputable def ec81416_4995_1_2793 :
    Nat → Real → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 309475269940474150144441240) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 309475269940474150144441240) ec81416_4995_1_612) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 309475269940474150144441240) ec81416_4995_1_612 (ec81416_4995_1_2279 i) (ec81416_4995_1_2760 D c i k)

@[reducible] noncomputable def ec81416_4995_1_2795 :
    Nat → Real → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 329848979468800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 329848979468800) ec81416_4995_1_661) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 329848979468800) ec81416_4995_1_661 (ec81416_4995_1_2230 D c) (ec81416_4995_1_2769 D i k)

@[reducible] noncomputable def ec81416_4995_1_2796 :
    Nat → Real → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1267650599933081496660954054948) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1267650599933081496660954054948) ec81416_4995_1_581) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1267650599933081496660954054948) ec81416_4995_1_581 (ec81416_4995_1_2279 i) (ec81416_4995_1_2758 D c i k)

@[reducible] noncomputable def ec81416_4995_1_2797 :
    Nat → Real → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1267650599933081496592238772516) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1267650599933081496592238772516) ec81416_4995_1_591) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1267650599933081496592238772516) ec81416_4995_1_591 (ec81416_4995_1_2279 i) (ec81416_4995_1_2761 D c i k)

@[reducible] noncomputable def ec81416_4995_1_2798 :
    Nat → Real → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 329849196485456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 329849196485456) ec81416_4995_1_639) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 329849196485456) ec81416_4995_1_639 (ec81416_4995_1_2230 D c) (ec81416_4995_1_2768 D i k)

@[reducible] noncomputable def ec81416_4995_1_2799 :
    Nat → Real → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 65969774922240) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 65969774922240) ec81416_4995_1_659) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 65969774922240) ec81416_4995_1_659 (ec81416_4995_1_2230 D c) (ec81416_4995_1_2770 D i k)

@[reducible] noncomputable def ec81416_4995_1_2801 :
    Nat → Real → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2535301200161310898501254644004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2535301200161310898501254644004) ec81416_4995_1_557) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2535301200161310898501254644004) ec81416_4995_1_557 (ec81416_4995_1_2279 i) (ec81416_4995_1_2762 D c i k)

@[reducible] noncomputable def ec81416_4995_1_2803 :
    Nat → Real → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 19652296647915885970666037048) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19652296647915885970666037048) ec81416_4995_1_698) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 19652296647915885970666037048) ec81416_4995_1_698 (ec81416_4995_1_2265 i) (ec81416_4995_1_2766 D c i k)

@[reducible] noncomputable def ec81416_4995_1_2804 :
    Nat → Real → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 37138193799863778771085556760) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 37138193799863778771085556760) ec81416_4995_1_689) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 37138193799863778771085556760) ec81416_4995_1_689 (ec81416_4995_1_2265 i) (ec81416_4995_1_2767 D c i k)

@[reducible] noncomputable def ec81416_4995_1_2805 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 348274528111636334567940) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 348274528111636334567940) ec81416_4995_1_653) :=
  fun (i : Nat) (k : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 348274528111636334567940) ec81416_4995_1_653 (ec81416_4995_1_2272 i) (ec81416_4995_1_2777 i k)

@[reducible] noncomputable def ec81416_4995_1_2808 :
    Nat → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 96) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 96) ec81416_4995_1_498) :=
  fun (D i : Nat) (k : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 96) ec81416_4995_1_498 (ec81416_4995_1_2272 i) (ec81416_4995_1_2779 D i k)

@[reducible] noncomputable def ec81416_4995_1_2814 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 46468086191437308910507520) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 46468086191437308910507520) ec81416_4995_1_695) :=
  fun (i : Nat) (k : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 46468086191437308910507520) ec81416_4995_1_695 (ec81416_4995_1_2279 i) (ec81416_4995_1_2792 i k)

@[reducible] noncomputable def ec81416_4995_1_2815 :
    Nat → Real → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1267650599933081496660954054948) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1267650599933081496660954054948) ec81416_4995_1_641) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1267650599933081496660954054948) ec81416_4995_1_641 (ec81416_4995_1_2265 i) (ec81416_4995_1_2796 D c i k)

@[reducible] noncomputable def ec81416_4995_1_2816 :
    Nat → Real → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2535301200161310898501254644004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2535301200161310898501254644004) ec81416_4995_1_630) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2535301200161310898501254644004) ec81416_4995_1_630 (ec81416_4995_1_2265 i) (ec81416_4995_1_2801 D c i k)

@[reducible] noncomputable def ec81416_4995_1_2817 :
    Nat → Real → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 309475269940474150144441240) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 309475269940474150144441240) ec81416_4995_1_665) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 309475269940474150144441240) ec81416_4995_1_665 (ec81416_4995_1_2265 i) (ec81416_4995_1_2793 D c i k)

@[reducible] noncomputable def ec81416_4995_1_2818 :
    Nat → Real → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1267650599933081496592238772516) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1267650599933081496592238772516) ec81416_4995_1_636) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1267650599933081496592238772516) ec81416_4995_1_636 (ec81416_4995_1_2265 i) (ec81416_4995_1_2797 D c i k)

@[reducible] noncomputable def ec81416_4995_1_2823 :
    Nat → Real → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 329848979468800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 329848979468800) ec81416_4995_1_686) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 329848979468800) ec81416_4995_1_686 (ec81416_4995_1_2299 i) (ec81416_4995_1_2795 D c i k)

@[reducible] noncomputable def ec81416_4995_1_2824 :
    Nat → Real → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 329849196485456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 329849196485456) ec81416_4995_1_709) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 329849196485456) ec81416_4995_1_709 (ec81416_4995_1_2299 i) (ec81416_4995_1_2798 D c i k)

@[reducible] noncomputable def ec81416_4995_1_2826 :
    Nat → Real → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 65969774922240) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 65969774922240) ec81416_4995_1_715) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 65969774922240) ec81416_4995_1_715 (ec81416_4995_1_2299 i) (ec81416_4995_1_2799 D c i k)

@[reducible] noncomputable def ec81416_4995_1_2828 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 348274528111636334567940) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 348274528111636334567940) ec81416_4995_1_688) :=
  fun (i : Nat) (k : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 348274528111636334567940) ec81416_4995_1_688 (ec81416_4995_1_2265 i) (ec81416_4995_1_2805 i k)

@[reducible] noncomputable def ec81416_4995_1_2834 :
    Nat → Real → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 329848979468800) ec81416_4995_1_725 (ec81416_4995_1_2823 D c i k)

@[reducible] noncomputable def ec81416_4995_1_2835 :
    Nat → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 96) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 96) ec81416_4995_1_542) :=
  fun (D i : Nat) (k : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 96) ec81416_4995_1_542 (ec81416_4995_1_2265 i) (ec81416_4995_1_2808 D i k)

@[reducible] noncomputable def ec81416_4995_1_2836 :
    Nat → Real → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 65969774922240) ec81416_4995_1_734 (ec81416_4995_1_2826 D c i k)

@[reducible] noncomputable def ec81416_4995_1_2854 :
    Nat → Real → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7378697629483820652800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7378697629483820652800) ec81416_4995_1_696) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7378697629483820652800) ec81416_4995_1_696 (ec81416_4995_1_2451 D i k) (ec81416_4995_1_2786 c i k)

@[reducible] noncomputable def ec81416_4995_1_2855 :
    Nat → Real → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7378697629483820650400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7378697629483820650400) ec81416_4995_1_674) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7378697629483820650400) ec81416_4995_1_674 (ec81416_4995_1_2451 D i k) (ec81416_4995_1_2788 c i k)

@[reducible] noncomputable def ec81416_4995_1_2857 :
    Nat → Real → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 19652296647915885970666037048) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19652296647915885970666037048) ec81416_4995_1_728) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 19652296647915885970666037048) ec81416_4995_1_728 (ec81416_4995_1_2351 c i k) (ec81416_4995_1_2803 D c i k)

@[reducible] noncomputable def ec81416_4995_1_2858 :
    Nat → Real → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 37138193799863778771085556760) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 37138193799863778771085556760) ec81416_4995_1_744) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 37138193799863778771085556760) ec81416_4995_1_744 (ec81416_4995_1_2351 c i k) (ec81416_4995_1_2804 D c i k)

@[reducible] noncomputable def ec81416_4995_1_2865 :
    Nat → Real → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 309475269940474150144441240) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 309475269940474150144441240) ec81416_4995_1_685) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 309475269940474150144441240) ec81416_4995_1_685 (ec81416_4995_1_2272 i) (ec81416_4995_1_2817 D c i k)

@[reducible] noncomputable def ec81416_4995_1_2866 :
    Nat → Real → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2535301200161310898501254644004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2535301200161310898501254644004) ec81416_4995_1_684) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2535301200161310898501254644004) ec81416_4995_1_684 (ec81416_4995_1_2272 i) (ec81416_4995_1_2816 D c i k)

@[reducible] noncomputable def ec81416_4995_1_2867 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 46468086191437308910507520) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 46468086191437308910507520) ec81416_4995_1_747) :=
  fun (i : Nat) (k : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 46468086191437308910507520) ec81416_4995_1_747 (ec81416_4995_1_2272 i) (ec81416_4995_1_2814 i k)

@[reducible] noncomputable def ec81416_4995_1_2868 :
    Nat → Real → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1267650599933081496592238772516) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1267650599933081496592238772516) ec81416_4995_1_676) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1267650599933081496592238772516) ec81416_4995_1_676 (ec81416_4995_1_2272 i) (ec81416_4995_1_2818 D c i k)

@[reducible] noncomputable def ec81416_4995_1_2869 :
    Nat → Real → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1267650599933081496660954054948) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1267650599933081496660954054948) ec81416_4995_1_687) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1267650599933081496660954054948) ec81416_4995_1_687 (ec81416_4995_1_2272 i) (ec81416_4995_1_2815 D c i k)

@[reducible] noncomputable def ec81416_4995_1_2871 :
    Nat → Real → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 329849196485456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 329849196485456) ec81416_4995_1_742) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 329849196485456) ec81416_4995_1_742 (ec81416_4995_1_2282 k) (ec81416_4995_1_2824 D c i k)

@[reducible] noncomputable def ec81416_4995_1_2874 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 348274528111636334567940) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 348274528111636334567940) ec81416_4995_1_731) :=
  fun (i : Nat) (k : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 348274528111636334567940) ec81416_4995_1_731 (ec81416_4995_1_2302 i) (ec81416_4995_1_2828 i k)

@[reducible] noncomputable def ec81416_4995_1_2876 :
    Nat → Real → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 329849196485456) ec81416_4995_1_785 (ec81416_4995_1_2871 D c i k)

@[reducible] noncomputable def ec81416_4995_1_2878 :
    Nat → Real → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 309475269940474150144441240) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 309475269940474150144441240) ec81416_4995_1_729) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 309475269940474150144441240) ec81416_4995_1_729 (ec81416_4995_1_2223 c k) (ec81416_4995_1_2865 D c i k)

@[reducible] noncomputable def ec81416_4995_1_2888 :
    Nat → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 96) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 96) ec81416_4995_1_652) :=
  fun (D i : Nat) (k : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 96) ec81416_4995_1_652 (ec81416_4995_1_2307 i) (ec81416_4995_1_2835 D i k)

@[reducible] noncomputable def ec81416_4995_1_2889 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 348274528111636334567940) ec81416_4995_1_765 (ec81416_4995_1_2874 i k)

@[reducible] noncomputable def ec81416_4995_1_2894 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 46468086191437308910507520) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 46468086191437308910507520) ec81416_4995_1_766) :=
  fun (i : Nat) (k : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 46468086191437308910507520) ec81416_4995_1_766 (ec81416_4995_1_2265 i) (ec81416_4995_1_2867 i k)

@[reducible] noncomputable def ec81416_4995_1_2906 :
    Nat → Real → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7378697629483820650400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7378697629483820650400) ec81416_4995_1_743) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7378697629483820650400) ec81416_4995_1_743 (ec81416_4995_1_2375 D i k) (ec81416_4995_1_2855 D c i k)

@[reducible] noncomputable def ec81416_4995_1_2908 :
    Nat → Real → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7378697629483820652800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7378697629483820652800) ec81416_4995_1_748) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7378697629483820652800) ec81416_4995_1_748 (ec81416_4995_1_2375 D i k) (ec81416_4995_1_2854 D c i k)

@[reducible] noncomputable def ec81416_4995_1_2909 :
    Nat → Real → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1267650599933081496660954054948) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1267650599933081496660954054948) ec81416_4995_1_750) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1267650599933081496660954054948) ec81416_4995_1_750 (ec81416_4995_1_2351 c i k) (ec81416_4995_1_2869 D c i k)

@[reducible] noncomputable def ec81416_4995_1_2910 :
    Nat → Real → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2535301200161310898501254644004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2535301200161310898501254644004) ec81416_4995_1_722) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2535301200161310898501254644004) ec81416_4995_1_722 (ec81416_4995_1_2351 c i k) (ec81416_4995_1_2866 D c i k)

@[reducible] noncomputable def ec81416_4995_1_2911 :
    Nat → Real → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1267650599933081496592238772516) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1267650599933081496592238772516) ec81416_4995_1_746) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1267650599933081496592238772516) ec81416_4995_1_746 (ec81416_4995_1_2351 c i k) (ec81416_4995_1_2868 D c i k)

@[reducible] noncomputable def ec81416_4995_1_2913 :
    Nat → Real → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 309475269940474150144441240) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 309475269940474150144441240) ec81416_4995_1_775) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 309475269940474150144441240) ec81416_4995_1_775 (ec81416_4995_1_2253 i) (ec81416_4995_1_2878 D c i k)

@[reducible] noncomputable def ec81416_4995_1_2917 :
    Nat → Real → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 19652296647915885970666037048) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19652296647915885970666037048) ec81416_4995_1_774) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 19652296647915885970666037048) ec81416_4995_1_774 (ec81416_4995_1_2451 D i k) (ec81416_4995_1_2857 D c i k)

@[reducible] noncomputable def ec81416_4995_1_2918 :
    Nat → Real → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 37138193799863778771085556760) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 37138193799863778771085556760) ec81416_4995_1_782) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 37138193799863778771085556760) ec81416_4995_1_782 (ec81416_4995_1_2451 D i k) (ec81416_4995_1_2858 D c i k)

@[reducible] noncomputable def ec81416_4995_1_2920 :
    Nat → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 96) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 96) ec81416_4995_1_679) :=
  fun (D i : Nat) (k : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 96) ec81416_4995_1_679 (ec81416_4995_1_2302 i) (ec81416_4995_1_2888 D i k)

@[reducible] noncomputable def ec81416_4995_1_2921 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 46468086191437308910507520) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 46468086191437308910507520) ec81416_4995_1_791) :=
  fun (i : Nat) (k : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 46468086191437308910507520) ec81416_4995_1_791 (ec81416_4995_1_2302 i) (ec81416_4995_1_2894 i k)

@[reducible] noncomputable def ec81416_4995_1_2925 :
    Nat → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (D i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 96) ec81416_4995_1_732 (ec81416_4995_1_2920 D i k)

@[reducible] noncomputable def ec81416_4995_1_2931 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 46468086191437308910507520) ec81416_4995_1_846 (ec81416_4995_1_2921 i k)

@[reducible] noncomputable def ec81416_4995_1_2947 :
    Nat → Real → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 37138193799863778771085556760) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 37138193799863778771085556760) ec81416_4995_1_807) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 37138193799863778771085556760) ec81416_4995_1_807 (ec81416_4995_1_2255 c k) (ec81416_4995_1_2918 D c i k)

@[reducible] noncomputable def ec81416_4995_1_2948 :
    Nat → Real → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 19652296647915885970666037048) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19652296647915885970666037048) ec81416_4995_1_810) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 19652296647915885970666037048) ec81416_4995_1_810 (ec81416_4995_1_2252 k) (ec81416_4995_1_2917 D c i k)

@[reducible] noncomputable def ec81416_4995_1_2949 :
    Nat → Real → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 309475269940474150144441240) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 309475269940474150144441240) ec81416_4995_1_822) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 309475269940474150144441240) ec81416_4995_1_822 (ec81416_4995_1_2329 D i k) (ec81416_4995_1_2913 D c i k)

@[reducible] noncomputable def ec81416_4995_1_2950 :
    Nat → Real → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7378697629483820650400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7378697629483820650400) ec81416_4995_1_783) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7378697629483820650400) ec81416_4995_1_783 (ec81416_4995_1_2380 D i k) (ec81416_4995_1_2906 D c i k)

@[reducible] noncomputable def ec81416_4995_1_2951 :
    Nat → Real → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7378697629483820652800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7378697629483820652800) ec81416_4995_1_761) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7378697629483820652800) ec81416_4995_1_761 (ec81416_4995_1_2380 D i k) (ec81416_4995_1_2908 D c i k)

@[reducible] noncomputable def ec81416_4995_1_2953 :
    Nat → Real → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 37138193799863778771085556760) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 37138193799863778771085556760) ec81416_4995_1_863) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 37138193799863778771085556760) ec81416_4995_1_863 (ec81416_4995_1_50 c) (ec81416_4995_1_2947 D c i k)

@[reducible] noncomputable def ec81416_4995_1_2956 :
    Nat → Real → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1267650599933081496660954054948) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1267650599933081496660954054948) ec81416_4995_1_767) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1267650599933081496660954054948) ec81416_4995_1_767 (ec81416_4995_1_2451 D i k) (ec81416_4995_1_2909 D c i k)

@[reducible] noncomputable def ec81416_4995_1_2957 :
    Nat → Real → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1267650599933081496592238772516) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1267650599933081496592238772516) ec81416_4995_1_784) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1267650599933081496592238772516) ec81416_4995_1_784 (ec81416_4995_1_2451 D i k) (ec81416_4995_1_2911 D c i k)

@[reducible] noncomputable def ec81416_4995_1_2958 :
    Nat → Real → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 19652296647915885970666037048) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19652296647915885970666037048) ec81416_4995_1_834) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 19652296647915885970666037048) ec81416_4995_1_834 (ec81416_4995_1_2255 c k) (ec81416_4995_1_2948 D c i k)

@[reducible] noncomputable def ec81416_4995_1_2959 :
    Nat → Real → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2535301200161310898501254644004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2535301200161310898501254644004) ec81416_4995_1_780) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2535301200161310898501254644004) ec81416_4995_1_780 (ec81416_4995_1_2451 D i k) (ec81416_4995_1_2910 D c i k)

@[reducible] noncomputable def ec81416_4995_1_2961 :
    Nat → Real → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 309475269940474150144441240) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 309475269940474150144441240) ec81416_4995_1_837) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 309475269940474150144441240) ec81416_4995_1_837 (ec81416_4995_1_2252 k) (ec81416_4995_1_2949 D c i k)

@[reducible] noncomputable def ec81416_4995_1_2962 :
    Nat → Real → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 37138193799863778771085556760) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 37138193799863778771085556760) ec81416_4995_1_881) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 37138193799863778771085556760) ec81416_4995_1_881 (ec81416_4995_1_2235 k) (ec81416_4995_1_2953 D c i k)

@[reducible] noncomputable def ec81416_4995_1_2964 :
    Nat → Real → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 19652296647915885970666037048) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19652296647915885970666037048) ec81416_4995_1_911) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 19652296647915885970666037048) ec81416_4995_1_911 (ec81416_4995_1_50 c) (ec81416_4995_1_2958 D c i k)

@[reducible] noncomputable def ec81416_4995_1_2965 :
    Nat → Real → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1267650599933081496660954054948) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1267650599933081496660954054948) ec81416_4995_1_803) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1267650599933081496660954054948) ec81416_4995_1_803 (ec81416_4995_1_2223 c k) (ec81416_4995_1_2956 D c i k)

@[reducible] noncomputable def ec81416_4995_1_2966 :
    Nat → Real → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1267650599933081496592238772516) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1267650599933081496592238772516) ec81416_4995_1_794) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1267650599933081496592238772516) ec81416_4995_1_794 (ec81416_4995_1_2223 c k) (ec81416_4995_1_2957 D c i k)

@[reducible] noncomputable def ec81416_4995_1_2967 :
    Nat → Real → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2535301200161310898501254644004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2535301200161310898501254644004) ec81416_4995_1_798) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2535301200161310898501254644004) ec81416_4995_1_798 (ec81416_4995_1_2223 c k) (ec81416_4995_1_2959 D c i k)

@[reducible] noncomputable def ec81416_4995_1_2968 :
    Nat → Real → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7378697629483820650400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7378697629483820650400) ec81416_4995_1_825) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7378697629483820650400) ec81416_4995_1_825 (ec81416_4995_1_2307 i) (ec81416_4995_1_2950 D c i k)

@[reducible] noncomputable def ec81416_4995_1_2969 :
    Nat → Real → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7378697629483820652800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7378697629483820652800) ec81416_4995_1_809) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7378697629483820652800) ec81416_4995_1_809 (ec81416_4995_1_2307 i) (ec81416_4995_1_2951 D c i k)

@[reducible] noncomputable def ec81416_4995_1_2970 :
    Nat → Real → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 309475269940474150144441240) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 309475269940474150144441240) ec81416_4995_1_901) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 309475269940474150144441240) ec81416_4995_1_901 (ec81416_4995_1_2255 c k) (ec81416_4995_1_2961 D c i k)

@[reducible] noncomputable def ec81416_4995_1_2972 :
    Nat → Real → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 19652296647915885970666037048) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19652296647915885970666037048) ec81416_4995_1_939) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 19652296647915885970666037048) ec81416_4995_1_939 (ec81416_4995_1_2235 k) (ec81416_4995_1_2964 D c i k)

@[reducible] noncomputable def ec81416_4995_1_2973 :
    Nat → Real → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1267650599933081496660954054948) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1267650599933081496660954054948) ec81416_4995_1_860) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1267650599933081496660954054948) ec81416_4995_1_860 (ec81416_4995_1_2253 i) (ec81416_4995_1_2965 D c i k)

@[reducible] noncomputable def ec81416_4995_1_2975 :
    Nat → Real → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2535301200161310898501254644004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2535301200161310898501254644004) ec81416_4995_1_850) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2535301200161310898501254644004) ec81416_4995_1_850 (ec81416_4995_1_2253 i) (ec81416_4995_1_2967 D c i k)

@[reducible] noncomputable def ec81416_4995_1_2976 :
    Nat → Real → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1267650599933081496592238772516) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1267650599933081496592238772516) ec81416_4995_1_864) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1267650599933081496592238772516) ec81416_4995_1_864 (ec81416_4995_1_2253 i) (ec81416_4995_1_2966 D c i k)

@[reducible] noncomputable def ec81416_4995_1_2977 :
    Nat → Real → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 309475269940474150144441240) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 309475269940474150144441240) ec81416_4995_1_952) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 309475269940474150144441240) ec81416_4995_1_952 (ec81416_4995_1_50 c) (ec81416_4995_1_2970 D c i k)

@[reducible] noncomputable def ec81416_4995_1_2978 :
    Nat → Real → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 37138193799863778771085556760) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 37138193799863778771085556760) ec81416_4995_1_928) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 37138193799863778771085556760) ec81416_4995_1_928 (ec81416_4995_1_2321 i k) (ec81416_4995_1_2962 D c i k)

@[reducible] noncomputable def ec81416_4995_1_2980 :
    Nat → Real → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7378697629483820652800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7378697629483820652800) ec81416_4995_1_844) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7378697629483820652800) ec81416_4995_1_844 (ec81416_4995_1_2302 i) (ec81416_4995_1_2969 D c i k)

@[reducible] noncomputable def ec81416_4995_1_2981 :
    Nat → Real → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7378697629483820650400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7378697629483820650400) ec81416_4995_1_840) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7378697629483820650400) ec81416_4995_1_840 (ec81416_4995_1_2302 i) (ec81416_4995_1_2968 D c i k)

@[reducible] noncomputable def ec81416_4995_1_2982 :
    Nat → Real → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 309475269940474150144441240) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 309475269940474150144441240) ec81416_4995_1_992) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 309475269940474150144441240) ec81416_4995_1_992 (ec81416_4995_1_2235 k) (ec81416_4995_1_2977 D c i k)

@[reducible] noncomputable def ec81416_4995_1_2985 :
    Nat → Real → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7378697629483820650400) ec81416_4995_1_900 (ec81416_4995_1_2981 D c i k)

@[reducible] noncomputable def ec81416_4995_1_2988 :
    Nat → Real → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7378697629483820652800) ec81416_4995_1_909 (ec81416_4995_1_2980 D c i k)

@[reducible] noncomputable def ec81416_4995_1_3006 :
    Nat → Real → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 19652296647915885970666037048) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19652296647915885970666037048) ec81416_4995_1_983) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 19652296647915885970666037048) ec81416_4995_1_983 (ec81416_4995_1_2321 i k) (ec81416_4995_1_2972 D c i k)

@[reducible] noncomputable def ec81416_4995_1_3007 :
    Nat → Real → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1267650599933081496660954054948) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1267650599933081496660954054948) ec81416_4995_1_892) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1267650599933081496660954054948) ec81416_4995_1_892 (ec81416_4995_1_2277 i) (ec81416_4995_1_2973 D c i k)

@[reducible] noncomputable def ec81416_4995_1_3008 :
    Nat → Real → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2535301200161310898501254644004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2535301200161310898501254644004) ec81416_4995_1_889) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2535301200161310898501254644004) ec81416_4995_1_889 (ec81416_4995_1_2277 i) (ec81416_4995_1_2975 D c i k)

@[reducible] noncomputable def ec81416_4995_1_3010 :
    Nat → Real → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1267650599933081496592238772516) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1267650599933081496592238772516) ec81416_4995_1_899) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1267650599933081496592238772516) ec81416_4995_1_899 (ec81416_4995_1_2329 D i k) (ec81416_4995_1_2976 D c i k)

@[reducible] noncomputable def ec81416_4995_1_3011 :
    Nat → Real → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 37138193799863778771085556760) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 37138193799863778771085556760) ec81416_4995_1_1006) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 37138193799863778771085556760) ec81416_4995_1_1006 (ec81416_4995_1_2375 D i k) (ec81416_4995_1_2978 D c i k)

@[reducible] noncomputable def ec81416_4995_1_3012 :
    Nat → Real → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 309475269940474150144441240) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 309475269940474150144441240) ec81416_4995_1_1043) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 309475269940474150144441240) ec81416_4995_1_1043 (ec81416_4995_1_2278 i) (ec81416_4995_1_2982 D c i k)

@[reducible] noncomputable def ec81416_4995_1_3015 :
    Nat → Real → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1267650599933081496592238772516) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1267650599933081496592238772516) ec81416_4995_1_945) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1267650599933081496592238772516) ec81416_4995_1_945 (ec81416_4995_1_2252 k) (ec81416_4995_1_3010 D c i k)

@[reducible] noncomputable def ec81416_4995_1_3016 :
    Nat → Real → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2535301200161310898501254644004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2535301200161310898501254644004) ec81416_4995_1_943) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2535301200161310898501254644004) ec81416_4995_1_943 (ec81416_4995_1_2329 D i k) (ec81416_4995_1_3008 D c i k)

@[reducible] noncomputable def ec81416_4995_1_3017 :
    Nat → Real → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1267650599933081496660954054948) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1267650599933081496660954054948) ec81416_4995_1_938) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1267650599933081496660954054948) ec81416_4995_1_938 (ec81416_4995_1_2329 D i k) (ec81416_4995_1_3007 D c i k)

@[reducible] noncomputable def ec81416_4995_1_3018 :
    Nat → Real → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 19652296647915885970666037048) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19652296647915885970666037048) ec81416_4995_1_1039) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 19652296647915885970666037048) ec81416_4995_1_1039 (ec81416_4995_1_2375 D i k) (ec81416_4995_1_3006 D c i k)

@[reducible] noncomputable def ec81416_4995_1_3020 :
    Nat → Real → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 309475269940474150144441240) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 309475269940474150144441240) ec81416_4995_1_1074) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 309475269940474150144441240) ec81416_4995_1_1074 (ec81416_4995_1_2302 i) (ec81416_4995_1_3012 D c i k)

@[reducible] noncomputable def ec81416_4995_1_3021 :
    Nat → Real → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1267650599933081496592238772516) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1267650599933081496592238772516) ec81416_4995_1_984) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1267650599933081496592238772516) ec81416_4995_1_984 (ec81416_4995_1_2255 c k) (ec81416_4995_1_3015 D c i k)

@[reducible] noncomputable def ec81416_4995_1_3027 :
    Nat → Real → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 309475269940474150144441240) ec81416_4995_1_1113 (ec81416_4995_1_3020 D c i k)

@[reducible] noncomputable def ec81416_4995_1_3037 :
    Nat → Real → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1267650599933081496660954054948) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1267650599933081496660954054948) ec81416_4995_1_1001) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1267650599933081496660954054948) ec81416_4995_1_1001 (ec81416_4995_1_2252 k) (ec81416_4995_1_3017 D c i k)

@[reducible] noncomputable def ec81416_4995_1_3038 :
    Nat → Real → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2535301200161310898501254644004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2535301200161310898501254644004) ec81416_4995_1_987) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2535301200161310898501254644004) ec81416_4995_1_987 (ec81416_4995_1_2252 k) (ec81416_4995_1_3016 D c i k)

@[reducible] noncomputable def ec81416_4995_1_3040 :
    Nat → Real → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 37138193799863778771085556760) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 37138193799863778771085556760) ec81416_4995_1_1014) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 37138193799863778771085556760) ec81416_4995_1_1014 (ec81416_4995_1_2380 D i k) (ec81416_4995_1_3011 D c i k)

@[reducible] noncomputable def ec81416_4995_1_3041 :
    Nat → Real → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1267650599933081496592238772516) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1267650599933081496592238772516) ec81416_4995_1_1042) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1267650599933081496592238772516) ec81416_4995_1_1042 (ec81416_4995_1_50 c) (ec81416_4995_1_3021 D c i k)

@[reducible] noncomputable def ec81416_4995_1_3043 :
    Nat → Real → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2535301200161310898501254644004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2535301200161310898501254644004) ec81416_4995_1_1031) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2535301200161310898501254644004) ec81416_4995_1_1031 (ec81416_4995_1_2255 c k) (ec81416_4995_1_3038 D c i k)

@[reducible] noncomputable def ec81416_4995_1_3044 :
    Nat → Real → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1267650599933081496660954054948) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1267650599933081496660954054948) ec81416_4995_1_1040) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1267650599933081496660954054948) ec81416_4995_1_1040 (ec81416_4995_1_2255 c k) (ec81416_4995_1_3037 D c i k)

@[reducible] noncomputable def ec81416_4995_1_3045 :
    Nat → Real → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1267650599933081496592238772516) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1267650599933081496592238772516) ec81416_4995_1_1075) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1267650599933081496592238772516) ec81416_4995_1_1075 (ec81416_4995_1_2235 k) (ec81416_4995_1_3041 D c i k)

@[reducible] noncomputable def ec81416_4995_1_3046 :
    Nat → Real → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 19652296647915885970666037048) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19652296647915885970666037048) ec81416_4995_1_1086) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 19652296647915885970666037048) ec81416_4995_1_1086 (ec81416_4995_1_2380 D i k) (ec81416_4995_1_3018 D c i k)

@[reducible] noncomputable def ec81416_4995_1_3050 :
    Nat → Real → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 37138193799863778771085556760) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 37138193799863778771085556760) ec81416_4995_1_1085) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 37138193799863778771085556760) ec81416_4995_1_1085 (ec81416_4995_1_2302 i) (ec81416_4995_1_3040 D c i k)

@[reducible] noncomputable def ec81416_4995_1_3051 :
    Nat → Real → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2535301200161310898501254644004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2535301200161310898501254644004) ec81416_4995_1_1091) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2535301200161310898501254644004) ec81416_4995_1_1091 (ec81416_4995_1_50 c) (ec81416_4995_1_3043 D c i k)

@[reducible] noncomputable def ec81416_4995_1_3052 :
    Nat → Real → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1267650599933081496660954054948) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1267650599933081496660954054948) ec81416_4995_1_1062) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1267650599933081496660954054948) ec81416_4995_1_1062 (ec81416_4995_1_50 c) (ec81416_4995_1_3044 D c i k)

@[reducible] noncomputable def ec81416_4995_1_3056 :
    Nat → Real → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 37138193799863778771085556760) ec81416_4995_1_1105 (ec81416_4995_1_3050 D c i k)

@[reducible] noncomputable def ec81416_4995_1_3067 :
    Nat → Real → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1267650599933081496660954054948) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1267650599933081496660954054948) ec81416_4995_1_1130) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1267650599933081496660954054948) ec81416_4995_1_1130 (ec81416_4995_1_2235 k) (ec81416_4995_1_3052 D c i k)

@[reducible] noncomputable def ec81416_4995_1_3068 :
    Nat → Real → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2535301200161310898501254644004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2535301200161310898501254644004) ec81416_4995_1_1117) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2535301200161310898501254644004) ec81416_4995_1_1117 (ec81416_4995_1_2235 k) (ec81416_4995_1_3051 D c i k)

@[reducible] noncomputable def ec81416_4995_1_3070 :
    Nat → Real → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1267650599933081496592238772516) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1267650599933081496592238772516) ec81416_4995_1_1104) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1267650599933081496592238772516) ec81416_4995_1_1104 (ec81416_4995_1_2278 i) (ec81416_4995_1_3045 D c i k)

@[reducible] noncomputable def ec81416_4995_1_3071 :
    Nat → Real → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 19652296647915885970666037048) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19652296647915885970666037048) ec81416_4995_1_1124) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 19652296647915885970666037048) ec81416_4995_1_1124 (ec81416_4995_1_2302 i) (ec81416_4995_1_3046 D c i k)

@[reducible] noncomputable def ec81416_4995_1_3074 :
    Nat → Real → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 19652296647915885970666037048) ec81416_4995_1_1157 (ec81416_4995_1_3071 D c i k)

@[reducible] noncomputable def ec81416_4995_1_3085 :
    Nat → Real → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2535301200161310898501254644004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2535301200161310898501254644004) ec81416_4995_1_1139) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2535301200161310898501254644004) ec81416_4995_1_1139 (ec81416_4995_1_2278 i) (ec81416_4995_1_3068 D c i k)

@[reducible] noncomputable def ec81416_4995_1_3086 :
    Nat → Real → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1267650599933081496660954054948) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1267650599933081496660954054948) ec81416_4995_1_1148) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1267650599933081496660954054948) ec81416_4995_1_1148 (ec81416_4995_1_2278 i) (ec81416_4995_1_3067 D c i k)

@[reducible] noncomputable def ec81416_4995_1_3087 :
    Nat → Real → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1267650599933081496592238772516) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1267650599933081496592238772516) ec81416_4995_1_1152) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1267650599933081496592238772516) ec81416_4995_1_1152 (ec81416_4995_1_2307 i) (ec81416_4995_1_3070 D c i k)

@[reducible] noncomputable def ec81416_4995_1_3088 :
    Nat → Real → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2535301200161310898501254644004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2535301200161310898501254644004) ec81416_4995_1_1182) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2535301200161310898501254644004) ec81416_4995_1_1182 (ec81416_4995_1_2307 i) (ec81416_4995_1_3085 D c i k)

@[reducible] noncomputable def ec81416_4995_1_3089 :
    Nat → Real → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1267650599933081496660954054948) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1267650599933081496660954054948) ec81416_4995_1_1191) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1267650599933081496660954054948) ec81416_4995_1_1191 (ec81416_4995_1_2307 i) (ec81416_4995_1_3086 D c i k)

@[reducible] noncomputable def ec81416_4995_1_3090 :
    Nat → Real → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1267650599933081496592238772516) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1267650599933081496592238772516) ec81416_4995_1_1178) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1267650599933081496592238772516) ec81416_4995_1_1178 (ec81416_4995_1_2302 i) (ec81416_4995_1_3087 D c i k)

@[reducible] noncomputable def ec81416_4995_1_3092 :
    Nat → Real → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1267650599933081496592238772516) ec81416_4995_1_1208 (ec81416_4995_1_3090 D c i k)

@[reducible] noncomputable def ec81416_4995_1_3109 :
    Nat → Real → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1267650599933081496660954054948) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1267650599933081496660954054948) ec81416_4995_1_1197) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1267650599933081496660954054948) ec81416_4995_1_1197 (ec81416_4995_1_2302 i) (ec81416_4995_1_3089 D c i k)

@[reducible] noncomputable def ec81416_4995_1_3110 :
    Nat → Real → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2535301200161310898501254644004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2535301200161310898501254644004) ec81416_4995_1_1198) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2535301200161310898501254644004) ec81416_4995_1_1198 (ec81416_4995_1_2302 i) (ec81416_4995_1_3088 D c i k)

@[reducible] noncomputable def ec81416_4995_1_3118 :
    Nat → Real → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2535301200161310898501254644004) ec81416_4995_1_1246 (ec81416_4995_1_3110 D c i k)

@[reducible] noncomputable def ec81416_4995_1_3119 :
    Nat → Real → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1267650599933081496660954054948) ec81416_4995_1_1249 (ec81416_4995_1_3109 D c i k)

@[reducible] noncomputable def ec81416_4995_1_3734 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 46468086191437308910507520) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 46468086191437308910507520) ec81416_4995_1_695) :=
  fun (i : Nat) (k : Real) ↦ ec81416_4995_1_2814 i k

@[reducible] noncomputable def ec81416_4995_1_3745 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 65969774922240) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 65969774922240) ec81416_4995_1_51) :=
  fun (i : Nat) (k : Real) ↦ ec81416_4995_1_2413 i k

@[reducible] noncomputable def ec81416_4995_1_3747 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 46468086191437308910507520) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 46468086191437308910507520) ec81416_4995_1_575) :=
  fun (i : Nat) (k : Real) ↦ ec81416_4995_1_2753 i k

@[reducible] noncomputable def ec81416_4995_1_3750 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 329848979468800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 329848979468800) ec81416_4995_1_37) :=
  fun (i : Nat) (k : Real) ↦ ec81416_4995_1_2406 i k

@[reducible] noncomputable def ec81416_4995_1_3769 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (i : Nat) (k : Real) ↦ ec81416_4995_1_2570 i k

@[reducible] noncomputable def ec81416_4995_1_3772 :
    Nat → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 329848979468800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 329848979468800) ec81416_4995_1_184) :=
  fun (D i : Nat) (k : Real) ↦ ec81416_4995_1_2686 D i k

@[reducible] noncomputable def ec81416_4995_1_3773 :
    Nat → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (D i : Nat) (k : Real) ↦ ec81416_4995_1_2925 D i k

@[reducible] noncomputable def ec81416_4995_1_3775 :
    Nat → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 65969774922240) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 65969774922240) ec81416_4995_1_203) :=
  fun (D i : Nat) (k : Real) ↦ ec81416_4995_1_2688 D i k

@[reducible] noncomputable def ec81416_4995_1_3785 :
    Nat → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 96) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 96) ec81416_4995_1_332) :=
  fun (D i : Nat) (k : Real) ↦ ec81416_4995_1_2779 D i k

@[reducible] noncomputable def ec81416_4995_1_3786 :
    Nat → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 96) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 96) ec81416_4995_1_498) :=
  fun (D i : Nat) (k : Real) ↦ ec81416_4995_1_2808 D i k

@[reducible] noncomputable def ec81416_4995_1_3791 :
    Nat → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 329848979468800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 329848979468800) ec81416_4995_1_118) :=
  fun (D i : Nat) (k : Real) ↦ ec81416_4995_1_2670 D i k

@[reducible] noncomputable def ec81416_4995_1_3794 :
    Nat → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 65969774922240) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 65969774922240) ec81416_4995_1_128) :=
  fun (D i : Nat) (k : Real) ↦ ec81416_4995_1_2671 D i k

@[reducible] noncomputable def ec81416_4995_1_3802 :
    Nat → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 96) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 96) ec81416_4995_1_225) :=
  fun (D i : Nat) (k : Real) ↦ ec81416_4995_1_2751 D i k

@[reducible] noncomputable def ec81416_4995_1_3807 :
    Nat → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 96) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 96) ec81416_4995_1_32) :=
  fun (D i : Nat) (k : Real) ↦ ec81416_4995_1_2617 D i k

@[reducible] noncomputable def ec81416_4995_1_3810 :
    Nat → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (D i : Nat) (k : Real) ↦ ec81416_4995_1_2691 D i k

@[reducible] noncomputable def ec81416_4995_1_3811 :
    Nat → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83886280) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83886280) ec81416_4995_1_7) :=
  fun (D i : Nat) (k : Real) ↦ ec81416_4995_1_2468 D i k

@[reducible] noncomputable def ec81416_4995_1_3812 :
    Nat → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 65969774922240) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 65969774922240) ec81416_4995_1_460) :=
  fun (D i : Nat) (k : Real) ↦ ec81416_4995_1_2733 D i k

@[reducible] noncomputable def ec81416_4995_1_3814 :
    Nat → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 96) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 96) ec81416_4995_1_109) :=
  fun (D i : Nat) (k : Real) ↦ ec81416_4995_1_2699 D i k

@[reducible] noncomputable def ec81416_4995_1_3815 :
    Nat → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 96) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 96) ec81416_4995_1_652) :=
  fun (D i : Nat) (k : Real) ↦ ec81416_4995_1_2888 D i k

@[reducible] noncomputable def ec81416_4995_1_3823 :
    Nat → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83886280) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83886280) ec81416_4995_1_145) :=
  fun (D i : Nat) (k : Real) ↦ ec81416_4995_1_2534 D i k

@[reducible] noncomputable def ec81416_4995_1_3824 :
    Nat → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 96) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 96) ec81416_4995_1_542) :=
  fun (D i : Nat) (k : Real) ↦ ec81416_4995_1_2835 D i k

@[reducible] noncomputable def ec81416_4995_1_3828 :
    Real → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7378697629483820650400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7378697629483820650400) ec81416_4995_1_658) :=
  fun (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_2788 c i k

@[reducible] noncomputable def ec81416_4995_1_3835 :
    Nat → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 329848979468800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 329848979468800) ec81416_4995_1_503) :=
  fun (D i : Nat) (k : Real) ↦ ec81416_4995_1_2731 D i k

@[reducible] noncomputable def ec81416_4995_1_3836 :
    Nat → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (D i : Nat) (k : Real) ↦ ec81416_4995_1_2594 D i k

@[reducible] noncomputable def ec81416_4995_1_3837 :
    Real → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7378697629483820652800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7378697629483820652800) ec81416_4995_1_668) :=
  fun (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_2786 c i k

@[reducible] noncomputable def ec81416_4995_1_3838 :
    Nat → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 838886360) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 838886360) ec81416_4995_1_140) :=
  fun (D i : Nat) (k : Real) ↦ ec81416_4995_1_2475 D i k

@[reducible] noncomputable def ec81416_4995_1_3844 :
    Nat → Real → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 37138193799863778771085556760) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 37138193799863778771085556760) ec81416_4995_1_744) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_2858 D c i k

@[reducible] noncomputable def ec81416_4995_1_3850 :
    Nat → Real → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_2988 D c i k

@[reducible] noncomputable def ec81416_4995_1_3865 :
    Nat → Real → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 329849196485456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 329849196485456) ec81416_4995_1_709) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_2824 D c i k

@[reducible] noncomputable def ec81416_4995_1_3868 :
    Nat → Real → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_2836 D c i k

@[reducible] noncomputable def ec81416_4995_1_3881 :
    Nat → Real → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 329849196485456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 329849196485456) ec81416_4995_1_639) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_2798 D c i k

@[reducible] noncomputable def ec81416_4995_1_3882 :
    Nat → Real → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 19652296647915885970666037048) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19652296647915885970666037048) ec81416_4995_1_728) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_2857 D c i k

@[reducible] noncomputable def ec81416_4995_1_3884 :
    Nat → Real → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_2876 D c i k

@[reducible] noncomputable def ec81416_4995_1_3896 :
    Nat → Real → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_2834 D c i k

@[reducible] noncomputable def ec81416_4995_1_3906 :
    Nat → Real → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_2985 D c i k

@[reducible] noncomputable def ec81416_4995_1_3971 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 65969774922240) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 65969774922240) ec81416_4995_1_51) :=
  fun (i : Nat) (k : Real) ↦ ec81416_4995_1_3745 i k

@[reducible] noncomputable def ec81416_4995_1_3974 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 46468086191437308910507520) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 46468086191437308910507520) ec81416_4995_1_575) :=
  fun (i : Nat) (k : Real) ↦ ec81416_4995_1_3747 i k

@[reducible] noncomputable def ec81416_4995_1_3977 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (i : Nat) (k : Real) ↦ ec81416_4995_1_3769 i k

@[reducible] noncomputable def ec81416_4995_1_3982 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 46468086191437308910507520) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 46468086191437308910507520) ec81416_4995_1_695) :=
  fun (i : Nat) (k : Real) ↦ ec81416_4995_1_3734 i k

@[reducible] noncomputable def ec81416_4995_1_3993 :
    Nat → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 96) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 96) ec81416_4995_1_32) :=
  fun (D i : Nat) (k : Real) ↦ ec81416_4995_1_3807 D i k

@[reducible] noncomputable def ec81416_4995_1_3995 :
    Nat → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (D i : Nat) (k : Real) ↦ ec81416_4995_1_3773 D i k

@[reducible] noncomputable def ec81416_4995_1_3998 :
    Nat → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 96) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 96) ec81416_4995_1_498) :=
  fun (D i : Nat) (k : Real) ↦ ec81416_4995_1_3786 D i k

@[reducible] noncomputable def ec81416_4995_1_3999 :
    Nat → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 96) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 96) ec81416_4995_1_109) :=
  fun (D i : Nat) (k : Real) ↦ ec81416_4995_1_3814 D i k

@[reducible] noncomputable def ec81416_4995_1_4003 :
    Nat → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 65969774922240) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 65969774922240) ec81416_4995_1_460) :=
  fun (D i : Nat) (k : Real) ↦ ec81416_4995_1_3812 D i k

@[reducible] noncomputable def ec81416_4995_1_4004 :
    Nat → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 96) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 96) ec81416_4995_1_225) :=
  fun (D i : Nat) (k : Real) ↦ ec81416_4995_1_3802 D i k

@[reducible] noncomputable def ec81416_4995_1_4009 :
    Nat → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 65969774922240) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 65969774922240) ec81416_4995_1_203) :=
  fun (D i : Nat) (k : Real) ↦ ec81416_4995_1_3775 D i k

@[reducible] noncomputable def ec81416_4995_1_4011 :
    Nat → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 65969774922240) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 65969774922240) ec81416_4995_1_128) :=
  fun (D i : Nat) (k : Real) ↦ ec81416_4995_1_3794 D i k

@[reducible] noncomputable def ec81416_4995_1_4012 :
    Nat → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 96) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 96) ec81416_4995_1_542) :=
  fun (D i : Nat) (k : Real) ↦ ec81416_4995_1_3824 D i k

@[reducible] noncomputable def ec81416_4995_1_4019 :
    Nat → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 96) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 96) ec81416_4995_1_332) :=
  fun (D i : Nat) (k : Real) ↦ ec81416_4995_1_3785 D i k

@[reducible] noncomputable def ec81416_4995_1_4021 :
    Nat → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 96) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 96) ec81416_4995_1_652) :=
  fun (D i : Nat) (k : Real) ↦ ec81416_4995_1_3815 D i k

@[reducible] noncomputable def ec81416_4995_1_4030 :
    Nat → Real → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3868 D c i k

@[reducible] noncomputable def ec81416_4995_1_4034 :
    Nat → Real → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 19652296647915885970666037048) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19652296647915885970666037048) ec81416_4995_1_728) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3882 D c i k

@[reducible] noncomputable def ec81416_4995_1_4042 :
    Nat → Real → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 329849196485456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 329849196485456) ec81416_4995_1_709) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3865 D c i k

@[reducible] noncomputable def ec81416_4995_1_4057 :
    Nat → Real → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 37138193799863778771085556760) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 37138193799863778771085556760) ec81416_4995_1_744) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3844 D c i k

@[reducible] noncomputable def ec81416_4995_1_4059 :
    Nat → Real → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3884 D c i k

@[reducible] noncomputable def ec81416_4995_1_4074 :
    Nat → Real → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 329849196485456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 329849196485456) ec81416_4995_1_639) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3881 D c i k

@[reducible] noncomputable def ec81416_4995_1_4089 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 329848979468800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 329848979468800) ec81416_4995_1_37) :=
  fun (i : Nat) (k : Real) ↦ ec81416_4995_1_3750 i k

@[reducible] noncomputable def ec81416_4995_1_4095 :
    Nat → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83886280) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83886280) ec81416_4995_1_7) :=
  fun (D i : Nat) (k : Real) ↦ ec81416_4995_1_3811 D i k

@[reducible] noncomputable def ec81416_4995_1_4098 :
    Nat → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 329848979468800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 329848979468800) ec81416_4995_1_503) :=
  fun (D i : Nat) (k : Real) ↦ ec81416_4995_1_3835 D i k

@[reducible] noncomputable def ec81416_4995_1_4108 :
    Nat → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 329848979468800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 329848979468800) ec81416_4995_1_184) :=
  fun (D i : Nat) (k : Real) ↦ ec81416_4995_1_3772 D i k

@[reducible] noncomputable def ec81416_4995_1_4109 :
    Real → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7378697629483820652800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7378697629483820652800) ec81416_4995_1_668) :=
  fun (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3837 c i k

@[reducible] noncomputable def ec81416_4995_1_4111 :
    Nat → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (D i : Nat) (k : Real) ↦ ec81416_4995_1_3836 D i k

@[reducible] noncomputable def ec81416_4995_1_4113 :
    Nat → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 329848979468800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 329848979468800) ec81416_4995_1_118) :=
  fun (D i : Nat) (k : Real) ↦ ec81416_4995_1_3791 D i k

@[reducible] noncomputable def ec81416_4995_1_4119 :
    Real → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7378697629483820650400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7378697629483820650400) ec81416_4995_1_658) :=
  fun (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3828 c i k

@[reducible] noncomputable def ec81416_4995_1_4120 :
    Nat → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (D i : Nat) (k : Real) ↦ ec81416_4995_1_3810 D i k

@[reducible] noncomputable def ec81416_4995_1_4123 :
    Nat → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83886280) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83886280) ec81416_4995_1_145) :=
  fun (D i : Nat) (k : Real) ↦ ec81416_4995_1_3823 D i k

@[reducible] noncomputable def ec81416_4995_1_4134 :
    Nat → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 838886360) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 838886360) ec81416_4995_1_140) :=
  fun (D i : Nat) (k : Real) ↦ ec81416_4995_1_3838 D i k

@[reducible] noncomputable def ec81416_4995_1_4156 :
    Nat → Real → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3850 D c i k

@[reducible] noncomputable def ec81416_4995_1_4160 :
    Nat → Real → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3896 D c i k

@[reducible] noncomputable def ec81416_4995_1_4168 :
    Nat → Real → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3906 D c i k

@[reducible] noncomputable def ec81416_5232_1_0 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 96714065569170333892608120) (nat_lit 1)

@[reducible] noncomputable def ec81416_5232_1_1 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 483570327845851669463040004) (nat_lit 1)

@[reducible] noncomputable def ec81416_5232_1_2 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9671406556917033389260812) (nat_lit 1)

@[reducible] noncomputable def ec81416_5232_1_3 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278458516699086852) (nat_lit 1)

@[reducible] noncomputable def ec81416_5232_1_5 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44064) (nat_lit 1)

@[reducible] noncomputable def ec81416_5232_1_7 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404) (nat_lit 1)

@[reducible] noncomputable def ec81416_5232_1_8 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) (nat_lit 1)

@[reducible] noncomputable def ec81416_5232_1_10 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 544443479398527765070345993783411435110400) (nat_lit 1)

@[reducible] noncomputable def ec81416_5232_1_13 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 96714065569170333892608032) (nat_lit 1)

@[reducible] noncomputable def ec81416_5232_1_17 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 47160) (nat_lit 1)

@[reducible] noncomputable def ec81416_5232_1_20 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 96714065569170333892607992) (nat_lit 1)

@[reducible] noncomputable def ec81416_5232_1_21 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 73786976294838206476) (nat_lit 1)

@[reducible] noncomputable def ec81416_5232_1_22 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)

@[reducible] noncomputable def ec81416_5232_1_25 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 108) (nat_lit 1)

@[reducible] noncomputable def ec81416_5232_1_26 :
    Real → Real :=
  fun (c : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false c

@[reducible] noncomputable def ec81416_5232_1_27 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 190147469141652448771897602867300) (nat_lit 1)

@[reducible] noncomputable def ec81416_5232_1_28 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 676) (nat_lit 1)

@[reducible] noncomputable def ec81416_5232_1_29 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8892) (nat_lit 1)

@[reducible] noncomputable def ec81416_5232_1_31 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83888720) (nat_lit 1)

@[reducible] noncomputable def ec81416_5232_1_33 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 253514524902572851596731449289700) (nat_lit 1)

@[reducible] noncomputable def ec81416_5232_1_35 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 483570327845851669463040404) (nat_lit 1)

@[reducible] noncomputable def ec81416_5232_1_36 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 58153724815590056542583403203723264000) (nat_lit 1)

@[reducible] noncomputable def ec81416_5232_1_40 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 193428131138340667785216064) (nat_lit 1)

@[reducible] noncomputable def ec81416_5232_1_41 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 264) (nat_lit 1)

@[reducible] noncomputable def ec81416_5232_1_42 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 253529999153063918850168632116900) (nat_lit 1)

@[reducible] noncomputable def ec81416_5232_1_45 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) (nat_lit 1)

@[reducible] noncomputable def ec81416_5232_1_46 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12582916) (nat_lit 1)

@[reducible] noncomputable def ec81416_5232_1_51 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (nat_lit 1)

@[reducible] noncomputable def ec81416_5232_1_53 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 190147469141652448771897602867300) ec81416_5232_1_27

@[reducible] noncomputable def ec81416_5232_1_54 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278458516699086852) ec81416_5232_1_3

@[reducible] noncomputable def ec81416_5232_1_55 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12582916) ec81416_5232_1_46

@[reducible] noncomputable def ec81416_5232_1_56 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 483570327845851669463040404) ec81416_5232_1_35

@[reducible] noncomputable def ec81416_5232_1_57 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 96714065569170333892608032) ec81416_5232_1_13

@[reducible] noncomputable def ec81416_5232_1_58 :
    Real → Real :=
  fun (c : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) (ec81416_5232_1_26 c)

@[reducible] noncomputable def ec81416_5232_1_60 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 253514524902572851596731449289700) ec81416_5232_1_33

@[reducible] noncomputable def ec81416_5232_1_61 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404) ec81416_5232_1_7

@[reducible] noncomputable def ec81416_5232_1_63 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 58153724815590056542583403203723264000) ec81416_5232_1_36

@[reducible] noncomputable def ec81416_5232_1_64 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 544443479398527765070345993783411435110400) ec81416_5232_1_10

@[reducible] noncomputable def ec81416_5232_1_66 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 108) ec81416_5232_1_25

@[reducible] noncomputable def ec81416_5232_1_67 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) ec81416_5232_1_8

@[reducible] noncomputable def ec81416_5232_1_68 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9671406556917033389260812) ec81416_5232_1_2

@[reducible] noncomputable def ec81416_5232_1_69 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4835703278458516699086852) ec81416_5232_1_3 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4835703278458516699086852) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278458516699086852) ec81416_5232_1_3) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4835703278458516699086852) ec81416_5232_1_3

@[reducible] noncomputable def ec81416_5232_1_70 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 483570327845851669463040004) ec81416_5232_1_1

@[reducible] noncomputable def ec81416_5232_1_71 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 47160) ec81416_5232_1_17

@[reducible] noncomputable def ec81416_5232_1_72 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 253529999153063918850168632116900) ec81416_5232_1_42

@[reducible] noncomputable def ec81416_5232_1_73 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9671406556917033389260812) ec81416_5232_1_2 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9671406556917033389260812) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9671406556917033389260812) ec81416_5232_1_2) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9671406556917033389260812) ec81416_5232_1_2

@[reducible] noncomputable def ec81416_5232_1_74 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 264) ec81416_5232_1_41

@[reducible] noncomputable def ec81416_5232_1_75 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83888720) ec81416_5232_1_31

@[reducible] noncomputable def ec81416_5232_1_76 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44064) ec81416_5232_1_5

@[reducible] noncomputable def ec81416_5232_1_77 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 676) ec81416_5232_1_28

@[reducible] noncomputable def ec81416_5232_1_79 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 96714065569170333892607992) ec81416_5232_1_20

@[reducible] noncomputable def ec81416_5232_1_80 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec81416_5232_1_22

@[reducible] noncomputable def ec81416_5232_1_81 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8892) ec81416_5232_1_29

@[reducible] noncomputable def ec81416_5232_1_82 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 73786976294838206476) ec81416_5232_1_21

@[reducible] noncomputable def ec81416_5232_1_83 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) ec81416_5232_1_45

@[reducible] noncomputable def ec81416_5232_1_84 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 96714065569170333892608120) ec81416_5232_1_0

@[reducible] noncomputable def ec81416_5232_1_85 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 193428131138340667785216064) ec81416_5232_1_40

@[reducible] noncomputable def ec81416_5232_1_99 :
    Nat → Real :=
  fun (J : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec81416_5232_1_49 J)

@[reducible] noncomputable def ec81416_5232_1_109 :
    Nat → Real :=
  fun (D : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec81416_5232_1_48 D)

@[reducible] noncomputable def ec81416_5232_1_113 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 264) ec81416_5232_1_74

@[reducible] noncomputable def ec81416_5232_1_114 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9671406556917033389260812) ec81416_5232_1_68

@[reducible] noncomputable def ec81416_5232_1_115 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 483570327845851669463040404) ec81416_5232_1_56

@[reducible] noncomputable def ec81416_5232_1_120 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 96714065569170333892608120) ec81416_5232_1_84

@[reducible] noncomputable def ec81416_5232_1_121 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 58153724815590056542583403203723264000) ec81416_5232_1_63

@[reducible] noncomputable def ec81416_5232_1_122 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 190147469141652448771897602867300) ec81416_5232_1_53

@[reducible] noncomputable def ec81416_5232_1_124 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44064) ec81416_5232_1_76

@[reducible] noncomputable def ec81416_5232_1_127 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 253529999153063918850168632116900) ec81416_5232_1_72

@[reducible] noncomputable def ec81416_5232_1_129 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 193428131138340667785216064) ec81416_5232_1_85

@[reducible] noncomputable def ec81416_5232_1_130 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 544443479398527765070345993783411435110400) ec81416_5232_1_64

@[reducible] noncomputable def ec81416_5232_1_131 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 108) ec81416_5232_1_66

@[reducible] noncomputable def ec81416_5232_1_133 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9671406556917033389260812) ec81416_5232_1_68 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9671406556917033389260812) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9671406556917033389260812) ec81416_5232_1_68) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9671406556917033389260812) ec81416_5232_1_68

@[reducible] noncomputable def ec81416_5232_1_135 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12582916) ec81416_5232_1_55

@[reducible] noncomputable def ec81416_5232_1_137 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 96714065569170333892608032) ec81416_5232_1_57

@[reducible] noncomputable def ec81416_5232_1_138 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4835703278458516699086852) ec81416_5232_1_54 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4835703278458516699086852) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278458516699086852) ec81416_5232_1_54) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4835703278458516699086852) ec81416_5232_1_54

@[reducible] noncomputable def ec81416_5232_1_141 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 253514524902572851596731449289700) ec81416_5232_1_60

@[reducible] noncomputable def ec81416_5232_1_143 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 73786976294838206476) ec81416_5232_1_82

@[reducible] noncomputable def ec81416_5232_1_144 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83888720) ec81416_5232_1_75

@[reducible] noncomputable def ec81416_5232_1_146 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 47160) ec81416_5232_1_71

@[reducible] noncomputable def ec81416_5232_1_147 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278458516699086852) ec81416_5232_1_54

@[reducible] noncomputable def ec81416_5232_1_163 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec81416_5232_1_108

@[reducible] noncomputable def ec81416_5232_1_180 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9671406556917033389260812) ec81416_5232_1_114

@[reducible] noncomputable def ec81416_5232_1_189 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83888720) ec81416_5232_1_144

@[reducible] noncomputable def ec81416_5232_1_192 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 190147469141652448771897602867300) ec81416_5232_1_122

@[reducible] noncomputable def ec81416_5232_1_196 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 253529999153063918850168632116900) ec81416_5232_1_127

@[reducible] noncomputable def ec81416_5232_1_200 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44064) ec81416_5232_1_124

@[reducible] noncomputable def ec81416_5232_1_201 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 544443479398527765070345993783411435110400) ec81416_5232_1_130

@[reducible] noncomputable def ec81416_5232_1_208 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 253514524902572851596731449289700) ec81416_5232_1_141

@[reducible] noncomputable def ec81416_5232_1_215 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 47160) ec81416_5232_1_146

@[reducible] noncomputable def ec81416_5232_1_216 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4835703278458516699086852) ec81416_5232_1_147 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4835703278458516699086852) ec81416_5232_1_147

@[reducible] noncomputable def ec81416_5232_1_220 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 58153724815590056542583403203723264000) ec81416_5232_1_121

@[reducible] noncomputable def ec81416_5232_1_231 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 96714065569170333892608032) ec81416_5232_1_137

@[reducible] noncomputable def ec81416_5232_1_233 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 73786976294838206476) ec81416_5232_1_143

@[reducible] noncomputable def ec81416_5232_1_234 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 96714065569170333892608120) ec81416_5232_1_120

@[reducible] noncomputable def ec81416_5232_1_253 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4194308) (nat_lit 1) ec81416_5232_1_108 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4194308))

@[reducible] noncomputable def ec81416_5232_1_255 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 483570327845851669463040404) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 483570327845851669463040404) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 483570327845851669463040404) (nat_lit 1) ec81416_5232_1_108 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 483570327845851669463040404))

@[reducible] noncomputable def ec81416_5232_1_258 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 108) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 108) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 108) (nat_lit 1) ec81416_5232_1_108 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 108))

@[reducible] noncomputable def ec81416_5232_1_259 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 190147469141652448771897602867300) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 190147469141652448771897602867300) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 190147469141652448771897602867300) (nat_lit 1) ec81416_5232_1_108 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 190147469141652448771897602867300))

@[reducible] noncomputable def ec81416_5232_1_261 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) (nat_lit 1) ec81416_5232_1_108 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680))

@[reducible] noncomputable def ec81416_5232_1_262 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 47160) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 47160) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 47160) (nat_lit 1) ec81416_5232_1_108 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 47160))

@[reducible] noncomputable def ec81416_5232_1_263 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 544443479398527765070345993783411435110400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 544443479398527765070345993783411435110400) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 544443479398527765070345993783411435110400) (nat_lit 1) ec81416_5232_1_108 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 544443479398527765070345993783411435110400))

@[reducible] noncomputable def ec81416_5232_1_266 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12582916) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12582916) (nat_lit 1) ec81416_5232_1_108 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12582916))

@[reducible] noncomputable def ec81416_5232_1_267 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 253514524902572851596731449289700) ec81416_5232_1_208

@[reducible] noncomputable def ec81416_5232_1_270 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 253529999153063918850168632116900) ec81416_5232_1_196

@[reducible] noncomputable def ec81416_5232_1_272 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 483570327845851669463040004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 483570327845851669463040004) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 483570327845851669463040004) (nat_lit 1) ec81416_5232_1_108 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 483570327845851669463040004))

@[reducible] noncomputable def ec81416_5232_1_274 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8892) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8892) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8892) (nat_lit 1) ec81416_5232_1_108 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8892))

@[reducible] noncomputable def ec81416_5232_1_276 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44064) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44064) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44064) (nat_lit 1) ec81416_5232_1_108 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 44064))

@[reducible] noncomputable def ec81416_5232_1_279 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 253514524902572851596731449289700) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 253514524902572851596731449289700) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 253514524902572851596731449289700) (nat_lit 1) ec81416_5232_1_108 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 253514524902572851596731449289700))

@[reducible] noncomputable def ec81416_5232_1_281 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9671406556917033389260812) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9671406556917033389260812) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9671406556917033389260812) (nat_lit 1) ec81416_5232_1_108 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 9671406556917033389260812))

@[reducible] noncomputable def ec81416_5232_1_285 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 676) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 676) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 676) (nat_lit 1) ec81416_5232_1_108 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 676))

@[reducible] noncomputable def ec81416_5232_1_290 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 96714065569170333892608032) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 96714065569170333892608032) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 96714065569170333892608032) (nat_lit 1) ec81416_5232_1_108 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 96714065569170333892608032))

@[reducible] noncomputable def ec81416_5232_1_291 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 96714065569170333892607992) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 96714065569170333892607992) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 96714065569170333892607992) (nat_lit 1) ec81416_5232_1_108 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 96714065569170333892607992))

@[reducible] noncomputable def ec81416_5232_1_293 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 190147469141652448771897602867300) ec81416_5232_1_192

@[reducible] noncomputable def ec81416_5232_1_300 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 58153724815590056542583403203723264000) ec81416_5232_1_220

@[reducible] noncomputable def ec81416_5232_1_302 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83888720) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83888720) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 83888720) (nat_lit 1) ec81416_5232_1_108 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 83888720))

@[reducible] noncomputable def ec81416_5232_1_305 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 73786976294838206476) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 73786976294838206476) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 73786976294838206476) (nat_lit 1) ec81416_5232_1_108 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 73786976294838206476))

@[reducible] noncomputable def ec81416_5232_1_309 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 96714065569170333892608120) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 96714065569170333892608120) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 96714065569170333892608120) (nat_lit 1) ec81416_5232_1_108 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 96714065569170333892608120))

@[reducible] noncomputable def ec81416_5232_1_310 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4835703278458516699086852) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278458516699086852) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4835703278458516699086852) (nat_lit 1) ec81416_5232_1_108 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4835703278458516699086852))

@[reducible] noncomputable def ec81416_5232_1_312 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 193428131138340667785216064) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 193428131138340667785216064) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 193428131138340667785216064) (nat_lit 1) ec81416_5232_1_108 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 193428131138340667785216064))

@[reducible] noncomputable def ec81416_5232_1_313 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 253529999153063918850168632116900) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 253529999153063918850168632116900) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 253529999153063918850168632116900) (nat_lit 1) ec81416_5232_1_108 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 253529999153063918850168632116900))

@[reducible] noncomputable def ec81416_5232_1_315 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 544443479398527765070345993783411435110400) ec81416_5232_1_201

@[reducible] noncomputable def ec81416_5232_1_322 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 58153724815590056542583403203723264000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 58153724815590056542583403203723264000) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 58153724815590056542583403203723264000) (nat_lit 1) ec81416_5232_1_108 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 58153724815590056542583403203723264000))

@[reducible] noncomputable def ec81416_5232_1_329 :
    Nat → Real → Real :=
  fun (D : Nat) (c : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelope (ec81416_5232_1_58 c) (ec81416_5232_1_95 D)

@[reducible] noncomputable def ec81416_5232_1_335 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 253514524902572851596731449289700) ec81416_5232_1_267

@[reducible] noncomputable def ec81416_5232_1_354 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 544443479398527765070345993783411435110400) ec81416_5232_1_315

@[reducible] noncomputable def ec81416_5232_1_357 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 253529999153063918850168632116900) ec81416_5232_1_270

@[reducible] noncomputable def ec81416_5232_1_366 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 58153724815590056542583403203723264000) ec81416_5232_1_300

@[reducible] noncomputable def ec81416_5232_1_370 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 190147469141652448771897602867300) ec81416_5232_1_293

@[reducible] noncomputable def ec81416_5232_1_376 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 264) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 264) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 264) (nat_lit 1) ec81416_5232_1_163 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 264))

@[reducible] noncomputable def ec81416_5232_1_383 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 58153724815590056542583403203723264000) ec81416_5232_1_366

@[reducible] noncomputable def ec81416_5232_1_388 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 253514524902572851596731449289700) ec81416_5232_1_335

@[reducible] noncomputable def ec81416_5232_1_390 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 190147469141652448771897602867300) ec81416_5232_1_370

@[reducible] noncomputable def ec81416_5232_1_391 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 253529999153063918850168632116900) ec81416_5232_1_357

@[reducible] noncomputable def ec81416_5232_1_402 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 544443479398527765070345993783411435110400) ec81416_5232_1_354

@[reducible] noncomputable def ec81416_5232_1_415 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 58153724815590056542583403203723264000) ec81416_5232_1_383

@[reducible] noncomputable def ec81416_5232_1_417 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 253514524902572851596731449289700) ec81416_5232_1_388

@[reducible] noncomputable def ec81416_5232_1_429 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 190147469141652448771897602867300) ec81416_5232_1_390

@[reducible] noncomputable def ec81416_5232_1_431 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 544443479398527765070345993783411435110400) ec81416_5232_1_402

@[reducible] noncomputable def ec81416_5232_1_433 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 253529999153063918850168632116900) ec81416_5232_1_391

@[reducible] noncomputable def ec81416_5232_1_438 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 253514524902572851596731449289700) ec81416_5232_1_417

@[reducible] noncomputable def ec81416_5232_1_448 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 253529999153063918850168632116900) ec81416_5232_1_433

@[reducible] noncomputable def ec81416_5232_1_449 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 544443479398527765070345993783411435110400) ec81416_5232_1_431

@[reducible] noncomputable def ec81416_5232_1_450 :
    Nat → Nat → Real → Real :=
  fun (D J : Nat) (c : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelope (ec81416_5232_1_90 J) (ec81416_5232_1_329 D c)

@[reducible] noncomputable def ec81416_5232_1_451 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 58153724815590056542583403203723264000) ec81416_5232_1_415

@[reducible] noncomputable def ec81416_5232_1_452 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 190147469141652448771897602867300) ec81416_5232_1_429

@[reducible] noncomputable def ec81416_5232_1_455 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec81416_5232_1_441

@[reducible] noncomputable def ec81416_5232_1_456 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 253514524902572851596731449289700) ec81416_5232_1_438

@[reducible] noncomputable def ec81416_5232_1_458 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 253529999153063918850168632116900) ec81416_5232_1_448

@[reducible] noncomputable def ec81416_5232_1_459 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 190147469141652448771897602867300) ec81416_5232_1_452

@[reducible] noncomputable def ec81416_5232_1_461 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 58153724815590056542583403203723264000) ec81416_5232_1_451

@[reducible] noncomputable def ec81416_5232_1_463 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 544443479398527765070345993783411435110400) ec81416_5232_1_449

@[reducible] noncomputable def ec81416_5232_1_468 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 544443479398527765070345993783411435110400) ec81416_5232_1_463

@[reducible] noncomputable def ec81416_5232_1_469 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 253514524902572851596731449289700) ec81416_5232_1_456

@[reducible] noncomputable def ec81416_5232_1_474 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 190147469141652448771897602867300) ec81416_5232_1_459

@[reducible] noncomputable def ec81416_5232_1_475 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 58153724815590056542583403203723264000) ec81416_5232_1_461

@[reducible] noncomputable def ec81416_5232_1_477 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 253529999153063918850168632116900) ec81416_5232_1_458

@[reducible] noncomputable def ec81416_5232_1_478 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44064) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44064) ec81416_5232_1_5) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44064) ec81416_5232_1_5 ec81416_5232_1_163 ec81416_5232_1_276

@[reducible] noncomputable def ec81416_5232_1_479 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83888720) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83888720) ec81416_5232_1_31) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 83888720) ec81416_5232_1_31 ec81416_5232_1_163 ec81416_5232_1_302

@[reducible] noncomputable def ec81416_5232_1_481 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 253529999153063918850168632116900) ec81416_5232_1_477

@[reducible] noncomputable def ec81416_5232_1_482 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 58153724815590056542583403203723264000) ec81416_5232_1_475

@[reducible] noncomputable def ec81416_5232_1_485 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 190147469141652448771897602867300) ec81416_5232_1_474

@[reducible] noncomputable def ec81416_5232_1_486 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 544443479398527765070345993783411435110400) ec81416_5232_1_468

@[reducible] noncomputable def ec81416_5232_1_489 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 253514524902572851596731449289700) ec81416_5232_1_469

@[reducible] noncomputable def ec81416_5232_1_494 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 190147469141652448771897602867300) ec81416_5232_1_485

@[reducible] noncomputable def ec81416_5232_1_495 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 544443479398527765070345993783411435110400) ec81416_5232_1_486

@[reducible] noncomputable def ec81416_5232_1_496 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 253514524902572851596731449289700) ec81416_5232_1_489

@[reducible] noncomputable def ec81416_5232_1_497 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 253529999153063918850168632116900) ec81416_5232_1_481

@[reducible] noncomputable def ec81416_5232_1_498 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 58153724815590056542583403203723264000) ec81416_5232_1_482

@[reducible] noncomputable def ec81416_5232_1_509 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 253529999153063918850168632116900) ec81416_5232_1_497

@[reducible] noncomputable def ec81416_5232_1_510 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 58153724815590056542583403203723264000) ec81416_5232_1_498

@[reducible] noncomputable def ec81416_5232_1_511 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 253514524902572851596731449289700) ec81416_5232_1_496

@[reducible] noncomputable def ec81416_5232_1_516 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 190147469141652448771897602867300) ec81416_5232_1_494

@[reducible] noncomputable def ec81416_5232_1_523 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 253529999153063918850168632116900) ec81416_5232_1_509

@[reducible] noncomputable def ec81416_5232_1_527 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 253514524902572851596731449289700) ec81416_5232_1_511

@[reducible] noncomputable def ec81416_5232_1_533 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 190147469141652448771897602867300) ec81416_5232_1_516

@[reducible] noncomputable def ec81416_5232_1_551 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 253529999153063918850168632116900) ec81416_5232_1_523

@[reducible] noncomputable def ec81416_5232_1_558 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 190147469141652448771897602867300) ec81416_5232_1_533

@[reducible] noncomputable def ec81416_5232_1_560 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 253514524902572851596731449289700) ec81416_5232_1_527

@[reducible] noncomputable def ec81416_5232_1_572 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 190147469141652448771897602867300) ec81416_5232_1_558

@[reducible] noncomputable def ec81416_5232_1_573 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 253529999153063918850168632116900) ec81416_5232_1_551

@[reducible] noncomputable def ec81416_5232_1_575 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12582916) ec81416_5232_1_46) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12582916) ec81416_5232_1_46 ec81416_5232_1_441 ec81416_5232_1_266

@[reducible] noncomputable def ec81416_5232_1_576 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 253514524902572851596731449289700) ec81416_5232_1_560

@[reducible] noncomputable def ec81416_5232_1_585 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 253514524902572851596731449289700) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 253514524902572851596731449289700) ec81416_5232_1_33) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 253514524902572851596731449289700) ec81416_5232_1_33 ec81416_5232_1_455 ec81416_5232_1_279

@[reducible] noncomputable def ec81416_5232_1_586 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 544443479398527765070345993783411435110400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 544443479398527765070345993783411435110400) ec81416_5232_1_10) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 544443479398527765070345993783411435110400) ec81416_5232_1_10 ec81416_5232_1_455 ec81416_5232_1_263

@[reducible] noncomputable def ec81416_5232_1_587 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 253514524902572851596731449289700) ec81416_5232_1_576

@[reducible] noncomputable def ec81416_5232_1_593 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 108) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 108) ec81416_5232_1_25) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 108) ec81416_5232_1_25 ec81416_5232_1_455 ec81416_5232_1_258

@[reducible] noncomputable def ec81416_5232_1_596 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) ec81416_5232_1_45) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) ec81416_5232_1_45 ec81416_5232_1_455 ec81416_5232_1_261

@[reducible] noncomputable def ec81416_5232_1_598 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 58153724815590056542583403203723264000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 58153724815590056542583403203723264000) ec81416_5232_1_36) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 58153724815590056542583403203723264000) ec81416_5232_1_36 ec81416_5232_1_455 ec81416_5232_1_322

@[reducible] noncomputable def ec81416_5232_1_600 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 676) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 676) ec81416_5232_1_28) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 676) ec81416_5232_1_28 ec81416_5232_1_455 ec81416_5232_1_285

@[reducible] noncomputable def ec81416_5232_1_605 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 264) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 264) ec81416_5232_1_41) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 264) ec81416_5232_1_41 ec81416_5232_1_455 ec81416_5232_1_376

@[reducible] noncomputable def ec81416_5232_1_617 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 253514524902572851596731449289700) ec81416_5232_1_587

@[reducible] noncomputable def ec81416_5232_1_652 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec81416_5232_1_83 ec81416_5232_1_596

@[reducible] noncomputable def ec81416_5232_1_653 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 676) ec81416_5232_1_77 ec81416_5232_1_600

@[reducible] noncomputable def ec81416_5232_1_694 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 544443479398527765070345993783411435110400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 544443479398527765070345993783411435110400) ec81416_5232_1_64) :=
  fun (D : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 544443479398527765070345993783411435110400) ec81416_5232_1_64 (ec81416_5232_1_48 D) ec81416_5232_1_586

@[reducible] noncomputable def ec81416_5232_1_695 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 108) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 108) ec81416_5232_1_66) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 108) ec81416_5232_1_66 ec81416_5232_1_51 ec81416_5232_1_593

@[reducible] noncomputable def ec81416_5232_1_709 :
    Nat → Nat → Real → Real :=
  fun (D J : Nat) (c : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelope ec81416_5232_1_520 (ec81416_5232_1_450 D J c)

@[reducible] noncomputable def ec81416_5232_1_730 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83888720) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83888720) ec81416_5232_1_75) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 83888720) ec81416_5232_1_75 ec81416_5232_1_455 ec81416_5232_1_479

@[reducible] noncomputable def ec81416_5232_1_733 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44064) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44064) ec81416_5232_1_76) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44064) ec81416_5232_1_76 ec81416_5232_1_455 ec81416_5232_1_478

@[reducible] noncomputable def ec81416_5232_1_767 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 108) ec81416_5232_1_131 ec81416_5232_1_695

@[reducible] noncomputable def ec81416_5232_1_811 :
    Nat → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) ec81416_5232_1_8) :=
  fun (D J : Nat) (c : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4194308) ec81416_5232_1_8 (ec81416_5232_1_709 D J c) ec81416_5232_1_253

@[reducible] noncomputable def ec81416_5232_1_841 :
    Nat → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (D J : Nat) (c : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4194308) ec81416_5232_1_67 (ec81416_5232_1_811 D J c)

@[reducible] noncomputable def ec81416_5232_1_882 :
    Nat → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12582916) ec81416_5232_1_55) :=
  fun (D J : Nat) (c : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12582916) ec81416_5232_1_55 (ec81416_5232_1_709 D J c) ec81416_5232_1_575

@[reducible] noncomputable def ec81416_5232_1_901 :
    Nat → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (D J : Nat) (c : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12582916) ec81416_5232_1_135 (ec81416_5232_1_882 D J c)

@[reducible] noncomputable def ec81416_5232_1_1118 :
    Real → Real :=
  fun (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false k

@[reducible] noncomputable def ec81416_5232_1_1121 :
    Real → Real :=
  fun (m : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false m

@[reducible] noncomputable def ec81416_5232_1_1124 :
    Real → Real :=
  fun (i : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false i

@[reducible] noncomputable def ec81416_5232_1_1126 :
    Nat → Nat → Real → Real :=
  fun (D J : Nat) (c : Real) ↦ ec81416_5232_1_709 D J c

@[reducible] noncomputable def ec81416_5232_1_1132 :
    Real → Real :=
  fun (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec81416_5232_1_492 k)

@[reducible] noncomputable def ec81416_5232_1_1145 :
    Nat → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (D J : Nat) (c : Real) ↦ ec81416_5232_1_901 D J c

@[reducible] noncomputable def ec81416_5232_1_1147 :
    Real → Real :=
  fun (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec81416_5232_1_1120 k)

@[reducible] noncomputable def ec81416_5232_1_1149 :
    Real → Real :=
  fun (i : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec81416_5232_1_1124 i)

@[reducible] noncomputable def ec81416_5232_1_1150 :
    Nat → Real → Real :=
  fun (J : Nat) (i : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec81416_5232_1_1122 J i)

@[reducible] noncomputable def ec81416_5232_1_1151 :
    Real → Real :=
  fun (i : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec81416_5232_1_1116 i)

@[reducible] noncomputable def ec81416_5232_1_1152 :
    Real → Real → Real :=
  fun (c k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec81416_5232_1_1119 c k)

@[reducible] noncomputable def ec81416_5232_1_1154 :
    Real → Real :=
  fun (m : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec81416_5232_1_1123 m)

@[reducible] noncomputable def ec81416_5232_1_1155 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4835703278458516699086852) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278458516699086852) ec81416_5232_1_3) :=
  fun (i : Real) ↦ ec81416_5232_1_69 (ec81416_5232_1_1124 i) ec81416_5232_1_310

@[reducible] noncomputable def ec81416_5232_1_1164 :
    Nat → Real → Real :=
  fun (J : Nat) (i : Real) ↦ ec81416_5232_1_136 (ec81416_5232_1_49 J) (ec81416_5232_1_1124 i)

@[reducible] noncomputable def ec81416_5232_1_1165 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  fun (k : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (nat_lit 1) k (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

@[reducible] noncomputable def ec81416_5232_1_1166 :
    Real → Real :=
  fun (m : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec81416_5232_1_1144 m)

@[reducible] noncomputable def ec81416_5232_1_1169 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9671406556917033389260812) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9671406556917033389260812) ec81416_5232_1_2) :=
  fun (i : Real) ↦ ec81416_5232_1_73 (ec81416_5232_1_1151 i) ec81416_5232_1_281

@[reducible] noncomputable def ec81416_5232_1_1170 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 96714065569170333892608120) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 96714065569170333892608120) ec81416_5232_1_0) :=
  fun (k : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 96714065569170333892608120) ec81416_5232_1_0 (ec81416_5232_1_1118 k) ec81416_5232_1_309

@[reducible] noncomputable def ec81416_5232_1_1172 :
    Real → Real :=
  fun (i : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec81416_5232_1_1149 i)

@[reducible] noncomputable def ec81416_5232_1_1173 :
    Real → Real → Real :=
  fun (i m : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec81416_5232_1_1158 i m)

@[reducible] noncomputable def ec81416_5232_1_1175 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 193428131138340667785216064) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 193428131138340667785216064) ec81416_5232_1_40) :=
  fun (k : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 193428131138340667785216064) ec81416_5232_1_40 (ec81416_5232_1_1118 k) ec81416_5232_1_312

@[reducible] noncomputable def ec81416_5232_1_1176 :
    Real → Real :=
  fun (m : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec81416_5232_1_1154 m)

@[reducible] noncomputable def ec81416_5232_1_1181 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4835703278458516699086852) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278458516699086852) ec81416_5232_1_3) :=
  fun (J : Nat) (i : Real) ↦ ec81416_5232_1_69 (ec81416_5232_1_1164 J i) ec81416_5232_1_310

@[reducible] noncomputable def ec81416_5232_1_1184 :
    Nat → Real → Real :=
  fun (J : Nat) (i : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec81416_5232_1_1164 J i)

@[reducible] noncomputable def ec81416_5232_1_1185 :
    Nat → Real → Real :=
  fun (D : Nat) (m : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec81416_5232_1_1162 D m)

@[reducible] noncomputable def ec81416_5232_1_1194 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 483570327845851669463040004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 483570327845851669463040004) ec81416_5232_1_1) :=
  fun (m : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 483570327845851669463040004) ec81416_5232_1_1 (ec81416_5232_1_1154 m) ec81416_5232_1_272

@[reducible] noncomputable def ec81416_5232_1_1195 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 483570327845851669463040404) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 483570327845851669463040404) ec81416_5232_1_35) :=
  fun (m : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 483570327845851669463040404) ec81416_5232_1_35 (ec81416_5232_1_1154 m) ec81416_5232_1_255

@[reducible] noncomputable def ec81416_5232_1_1196 :
    Nat → Real → Real :=
  fun (D : Nat) (m : Real) ↦ ec81416_5232_1_136 (ec81416_5232_1_48 D) (ec81416_5232_1_1166 m)

@[reducible] noncomputable def ec81416_5232_1_1197 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9671406556917033389260812) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9671406556917033389260812) ec81416_5232_1_2) :=
  fun (i m : Real) ↦ ec81416_5232_1_73 (ec81416_5232_1_1173 i m) ec81416_5232_1_281

@[reducible] noncomputable def ec81416_5232_1_1198 :
    Real → Real :=
  fun (m : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec81416_5232_1_1176 m)

@[reducible] noncomputable def ec81416_5232_1_1199 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 58153724815590056542583403203723264000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 58153724815590056542583403203723264000) ec81416_5232_1_63) :=
  fun (m : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 58153724815590056542583403203723264000) ec81416_5232_1_63 (ec81416_5232_1_1154 m) ec81416_5232_1_598

@[reducible] noncomputable def ec81416_5232_1_1203 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 253529999153063918850168632116900) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 253529999153063918850168632116900) ec81416_5232_1_42) :=
  fun (D : Nat) (m : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 253529999153063918850168632116900) ec81416_5232_1_42 (ec81416_5232_1_1162 D m) ec81416_5232_1_313

@[reducible] noncomputable def ec81416_5232_1_1204 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404) (nat_lit 1)) :=
  fun (m : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404) (nat_lit 1) (ec81416_5232_1_1154 m) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 404))

@[reducible] noncomputable def ec81416_5232_1_1206 :
    Nat → Real → Real :=
  fun (D : Nat) (m : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec81416_5232_1_1182 D m)

@[reducible] noncomputable def ec81416_5232_1_1207 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9671406556917033389260812) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9671406556917033389260812) ec81416_5232_1_68) :=
  fun (i : Real) ↦ ec81416_5232_1_133 (ec81416_5232_1_1124 i) (ec81416_5232_1_1169 i)

@[reducible] noncomputable def ec81416_5232_1_1208 :
    Nat → Real → Real :=
  fun (D : Nat) (m : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec81416_5232_1_1196 D m)

@[reducible] noncomputable def ec81416_5232_1_1209 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 264) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 264) ec81416_5232_1_74) :=
  fun (m : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 264) ec81416_5232_1_74 (ec81416_5232_1_1176 m) ec81416_5232_1_605

@[reducible] noncomputable def ec81416_5232_1_1210 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83888720) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83888720) ec81416_5232_1_144) :=
  fun (i : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 83888720) ec81416_5232_1_144 (ec81416_5232_1_1172 i) ec81416_5232_1_730

@[reducible] noncomputable def ec81416_5232_1_1212 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4835703278458516699086852) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278458516699086852) ec81416_5232_1_54) :=
  fun (i : Real) ↦ ec81416_5232_1_138 (ec81416_5232_1_1149 i) (ec81416_5232_1_1155 i)

@[reducible] noncomputable def ec81416_5232_1_1214 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec81416_5232_1_22) :=
  fun (k : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) ec81416_5232_1_22 (ec81416_5232_1_492 k) (ec81416_5232_1_1165 k)

@[reducible] noncomputable def ec81416_5232_1_1218 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 73786976294838206476) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 73786976294838206476) ec81416_5232_1_21) :=
  fun (J : Nat) (i : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 73786976294838206476) ec81416_5232_1_21 (ec81416_5232_1_1184 J i) ec81416_5232_1_305

@[reducible] noncomputable def ec81416_5232_1_1224 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 544443479398527765070345993783411435110400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 544443479398527765070345993783411435110400) ec81416_5232_1_130) :=
  fun (D : Nat) (m : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 544443479398527765070345993783411435110400) ec81416_5232_1_130 (ec81416_5232_1_1176 m) (ec81416_5232_1_694 D)

@[reducible] noncomputable def ec81416_5232_1_1226 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (i : Real) ↦ ec81416_5232_1_216 (ec81416_5232_1_1212 i)

@[reducible] noncomputable def ec81416_5232_1_1227 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (m : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 483570327845851669463040004) ec81416_5232_1_70 (ec81416_5232_1_1194 m)

@[reducible] noncomputable def ec81416_5232_1_1230 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9671406556917033389260812) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9671406556917033389260812) ec81416_5232_1_68) :=
  fun (i m : Real) ↦ ec81416_5232_1_133 (ec81416_5232_1_1121 m) (ec81416_5232_1_1197 i m)

@[reducible] noncomputable def ec81416_5232_1_1240 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 58153724815590056542583403203723264000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 58153724815590056542583403203723264000) ec81416_5232_1_121) :=
  fun (D : Nat) (m : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 58153724815590056542583403203723264000) ec81416_5232_1_121 (ec81416_5232_1_48 D) (ec81416_5232_1_1199 m)

@[reducible] noncomputable def ec81416_5232_1_1244 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (i : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9671406556917033389260812) ec81416_5232_1_114 (ec81416_5232_1_1207 i)

@[reducible] noncomputable def ec81416_5232_1_1245 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec81416_5232_1_80 (ec81416_5232_1_1214 k)

@[reducible] noncomputable def ec81416_5232_1_1251 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 96714065569170333892608120) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 96714065569170333892608120) ec81416_5232_1_84) :=
  fun (k : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 96714065569170333892608120) ec81416_5232_1_84 (ec81416_5232_1_1132 k) (ec81416_5232_1_1170 k)

@[reducible] noncomputable def ec81416_5232_1_1255 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (m : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 264) ec81416_5232_1_113 (ec81416_5232_1_1209 m)

@[reducible] noncomputable def ec81416_5232_1_1257 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 47160) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 47160) ec81416_5232_1_17) :=
  fun (D : Nat) (m : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 47160) ec81416_5232_1_17 (ec81416_5232_1_1206 D m) ec81416_5232_1_262

@[reducible] noncomputable def ec81416_5232_1_1258 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (i : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 83888720) ec81416_5232_1_189 (ec81416_5232_1_1210 i)

@[reducible] noncomputable def ec81416_5232_1_1260 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8892) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8892) ec81416_5232_1_29) :=
  fun (D : Nat) (m : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8892) ec81416_5232_1_29 (ec81416_5232_1_1206 D m) ec81416_5232_1_274

@[reducible] noncomputable def ec81416_5232_1_1261 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 190147469141652448771897602867300) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 190147469141652448771897602867300) ec81416_5232_1_27) :=
  fun (D : Nat) (m : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 190147469141652448771897602867300) ec81416_5232_1_27 (ec81416_5232_1_1206 D m) ec81416_5232_1_259

@[reducible] noncomputable def ec81416_5232_1_1267 :
    Nat → Real → Real → Real :=
  fun (D : Nat) (m k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec81416_5232_1_1231 D m k)

@[reducible] noncomputable def ec81416_5232_1_1272 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 483570327845851669463040404) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 483570327845851669463040404) ec81416_5232_1_56) :=
  fun (m : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 483570327845851669463040404) ec81416_5232_1_56 (ec81416_5232_1_1121 m) (ec81416_5232_1_1195 m)

@[reducible] noncomputable def ec81416_5232_1_1273 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 193428131138340667785216064) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 193428131138340667785216064) ec81416_5232_1_85) :=
  fun (k : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 193428131138340667785216064) ec81416_5232_1_85 (ec81416_5232_1_1147 k) (ec81416_5232_1_1175 k)

@[reducible] noncomputable def ec81416_5232_1_1275 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404) ec81416_5232_1_7) :=
  fun (m : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404) ec81416_5232_1_7 (ec81416_5232_1_1121 m) (ec81416_5232_1_1204 m)

@[reducible] noncomputable def ec81416_5232_1_1279 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4835703278458516699086852) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278458516699086852) ec81416_5232_1_54) :=
  fun (J : Nat) (i : Real) ↦ ec81416_5232_1_138 (ec81416_5232_1_1184 J i) (ec81416_5232_1_1181 J i)

@[reducible] noncomputable def ec81416_5232_1_1281 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (D : Nat) (m : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8892) ec81416_5232_1_81 (ec81416_5232_1_1260 D m)

@[reducible] noncomputable def ec81416_5232_1_1282 :
    Nat → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 96714065569170333892608032) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 96714065569170333892608032) ec81416_5232_1_13) :=
  fun (D : Nat) (m k : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 96714065569170333892608032) ec81416_5232_1_13 (ec81416_5232_1_1231 D m k) ec81416_5232_1_290

@[reducible] noncomputable def ec81416_5232_1_1283 :
    Nat → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 253514524902572851596731449289700) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 253514524902572851596731449289700) ec81416_5232_1_60) :=
  fun (D : Nat) (m k : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 253514524902572851596731449289700) ec81416_5232_1_60 (ec81416_5232_1_1231 D m k) ec81416_5232_1_585

@[reducible] noncomputable def ec81416_5232_1_1286 :
    Nat → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 96714065569170333892607992) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 96714065569170333892607992) ec81416_5232_1_20) :=
  fun (D : Nat) (m k : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 96714065569170333892607992) ec81416_5232_1_20 (ec81416_5232_1_1231 D m k) ec81416_5232_1_291

@[reducible] noncomputable def ec81416_5232_1_1298 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 47160) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 47160) ec81416_5232_1_71) :=
  fun (D : Nat) (m : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 47160) ec81416_5232_1_71 ec81416_5232_1_455 (ec81416_5232_1_1257 D m)

@[reducible] noncomputable def ec81416_5232_1_1301 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (J : Nat) (i : Real) ↦ ec81416_5232_1_216 (ec81416_5232_1_1279 J i)

@[reducible] noncomputable def ec81416_5232_1_1302 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (m : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 483570327845851669463040404) ec81416_5232_1_115 (ec81416_5232_1_1272 m)

@[reducible] noncomputable def ec81416_5232_1_1304 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 193428131138340667785216064) ec81416_5232_1_129 (ec81416_5232_1_1273 k)

@[reducible] noncomputable def ec81416_5232_1_1305 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 96714065569170333892608120) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 96714065569170333892608120) ec81416_5232_1_120) :=
  fun (k : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 96714065569170333892608120) ec81416_5232_1_120 ec81416_5232_1_51 (ec81416_5232_1_1251 k)

@[reducible] noncomputable def ec81416_5232_1_1313 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (m : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 404) ec81416_5232_1_61 (ec81416_5232_1_1275 m)

@[reducible] noncomputable def ec81416_5232_1_1316 :
    Nat → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44064) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44064) ec81416_5232_1_124) :=
  fun (D : Nat) (m k : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44064) ec81416_5232_1_124 (ec81416_5232_1_1267 D m k) ec81416_5232_1_733

@[reducible] noncomputable def ec81416_5232_1_1317 :
    Nat → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (D : Nat) (m k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 96714065569170333892607992) ec81416_5232_1_79 (ec81416_5232_1_1286 D m k)

@[reducible] noncomputable def ec81416_5232_1_1320 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 73786976294838206476) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 73786976294838206476) ec81416_5232_1_82) :=
  fun (J : Nat) (i : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 73786976294838206476) ec81416_5232_1_82 (ec81416_5232_1_1149 i) (ec81416_5232_1_1218 J i)

@[reducible] noncomputable def ec81416_5232_1_1326 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 96714065569170333892608120) ec81416_5232_1_234 (ec81416_5232_1_1305 k)

@[reducible] noncomputable def ec81416_5232_1_1332 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9671406556917033389260812) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9671406556917033389260812) ec81416_5232_1_114) :=
  fun (i m : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9671406556917033389260812) ec81416_5232_1_114 (ec81416_5232_1_1151 i) (ec81416_5232_1_1230 i m)

@[reducible] noncomputable def ec81416_5232_1_1334 :
    Nat → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (D : Nat) (m k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44064) ec81416_5232_1_200 (ec81416_5232_1_1316 D m k)

@[reducible] noncomputable def ec81416_5232_1_1347 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 253529999153063918850168632116900) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 253529999153063918850168632116900) ec81416_5232_1_72) :=
  fun (D : Nat) (m : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 253529999153063918850168632116900) ec81416_5232_1_72 (ec81416_5232_1_1206 D m) (ec81416_5232_1_1203 D m)

@[reducible] noncomputable def ec81416_5232_1_1350 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (i m : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9671406556917033389260812) ec81416_5232_1_180 (ec81416_5232_1_1332 i m)

@[reducible] noncomputable def ec81416_5232_1_1353 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 58153724815590056542583403203723264000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 58153724815590056542583403203723264000) ec81416_5232_1_220) :=
  fun (D : Nat) (m : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 58153724815590056542583403203723264000) ec81416_5232_1_220 (ec81416_5232_1_1176 m) (ec81416_5232_1_1240 D m)

@[reducible] noncomputable def ec81416_5232_1_1355 :
    Nat → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 253514524902572851596731449289700) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 253514524902572851596731449289700) ec81416_5232_1_141) :=
  fun (D : Nat) (m k : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 253514524902572851596731449289700) ec81416_5232_1_141 (ec81416_5232_1_1132 k) (ec81416_5232_1_1283 D m k)

@[reducible] noncomputable def ec81416_5232_1_1358 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 73786976294838206476) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 73786976294838206476) ec81416_5232_1_143) :=
  fun (J : Nat) (i : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 73786976294838206476) ec81416_5232_1_143 (ec81416_5232_1_99 J) (ec81416_5232_1_1320 J i)

@[reducible] noncomputable def ec81416_5232_1_1360 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 190147469141652448771897602867300) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 190147469141652448771897602867300) ec81416_5232_1_53) :=
  fun (D : Nat) (m : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 190147469141652448771897602867300) ec81416_5232_1_53 (ec81416_5232_1_1185 D m) (ec81416_5232_1_1261 D m)

@[reducible] noncomputable def ec81416_5232_1_1361 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 544443479398527765070345993783411435110400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 544443479398527765070345993783411435110400) ec81416_5232_1_201) :=
  fun (D : Nat) (m : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 544443479398527765070345993783411435110400) ec81416_5232_1_201 (ec81416_5232_1_1208 D m) (ec81416_5232_1_1224 D m)

@[reducible] noncomputable def ec81416_5232_1_1363 :
    Nat → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 96714065569170333892608032) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 96714065569170333892608032) ec81416_5232_1_57) :=
  fun (D : Nat) (m k : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 96714065569170333892608032) ec81416_5232_1_57 (ec81416_5232_1_1182 D m) (ec81416_5232_1_1282 D m k)

@[reducible] noncomputable def ec81416_5232_1_1364 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (J : Nat) (i : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 73786976294838206476) ec81416_5232_1_233 (ec81416_5232_1_1358 J i)

@[reducible] noncomputable def ec81416_5232_1_1370 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 190147469141652448771897602867300) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 190147469141652448771897602867300) ec81416_5232_1_122) :=
  fun (D : Nat) (m : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 190147469141652448771897602867300) ec81416_5232_1_122 ec81416_5232_1_455 (ec81416_5232_1_1360 D m)

@[reducible] noncomputable def ec81416_5232_1_1372 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 544443479398527765070345993783411435110400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 544443479398527765070345993783411435110400) ec81416_5232_1_315) :=
  fun (D : Nat) (m : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 544443479398527765070345993783411435110400) ec81416_5232_1_315 (ec81416_5232_1_109 D) (ec81416_5232_1_1361 D m)

@[reducible] noncomputable def ec81416_5232_1_1373 :
    Nat → Nat → Real → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 253514524902572851596731449289700) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 253514524902572851596731449289700) ec81416_5232_1_208) :=
  fun (D J : Nat) (c m k : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 253514524902572851596731449289700) ec81416_5232_1_208 (ec81416_5232_1_1126 D J c) (ec81416_5232_1_1355 D m k)

@[reducible] noncomputable def ec81416_5232_1_1374 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 253529999153063918850168632116900) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 253529999153063918850168632116900) ec81416_5232_1_127) :=
  fun (D : Nat) (m : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 253529999153063918850168632116900) ec81416_5232_1_127 (ec81416_5232_1_1185 D m) (ec81416_5232_1_1347 D m)

@[reducible] noncomputable def ec81416_5232_1_1376 :
    Nat → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 47160) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 47160) ec81416_5232_1_146) :=
  fun (D : Nat) (m k : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 47160) ec81416_5232_1_146 (ec81416_5232_1_1267 D m k) (ec81416_5232_1_1298 D m)

@[reducible] noncomputable def ec81416_5232_1_1379 :
    Nat → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 96714065569170333892608032) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 96714065569170333892608032) ec81416_5232_1_137) :=
  fun (D : Nat) (m k : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 96714065569170333892608032) ec81416_5232_1_137 (ec81416_5232_1_1147 k) (ec81416_5232_1_1363 D m k)

@[reducible] noncomputable def ec81416_5232_1_1384 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 253529999153063918850168632116900) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 253529999153063918850168632116900) ec81416_5232_1_196) :=
  fun (D : Nat) (m : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 253529999153063918850168632116900) ec81416_5232_1_196 ec81416_5232_1_455 (ec81416_5232_1_1374 D m)

@[reducible] noncomputable def ec81416_5232_1_1385 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 58153724815590056542583403203723264000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 58153724815590056542583403203723264000) ec81416_5232_1_300) :=
  fun (D : Nat) (m : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 58153724815590056542583403203723264000) ec81416_5232_1_300 (ec81416_5232_1_1208 D m) (ec81416_5232_1_1353 D m)

@[reducible] noncomputable def ec81416_5232_1_1386 :
    Nat → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (D : Nat) (m k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 96714065569170333892608032) ec81416_5232_1_231 (ec81416_5232_1_1379 D m k)

@[reducible] noncomputable def ec81416_5232_1_1396 :
    Nat → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (D : Nat) (m k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 47160) ec81416_5232_1_215 (ec81416_5232_1_1376 D m k)

@[reducible] noncomputable def ec81416_5232_1_1406 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 190147469141652448771897602867300) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 190147469141652448771897602867300) ec81416_5232_1_192) :=
  fun (D : Nat) (m : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 190147469141652448771897602867300) ec81416_5232_1_192 (ec81416_5232_1_1196 D m) (ec81416_5232_1_1370 D m)

@[reducible] noncomputable def ec81416_5232_1_1409 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 58153724815590056542583403203723264000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 58153724815590056542583403203723264000) ec81416_5232_1_366) :=
  fun (D : Nat) (m : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 58153724815590056542583403203723264000) ec81416_5232_1_366 (ec81416_5232_1_109 D) (ec81416_5232_1_1385 D m)

@[reducible] noncomputable def ec81416_5232_1_1410 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 544443479398527765070345993783411435110400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 544443479398527765070345993783411435110400) ec81416_5232_1_354) :=
  fun (D : Nat) (m : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 544443479398527765070345993783411435110400) ec81416_5232_1_354 (ec81416_5232_1_1198 m) (ec81416_5232_1_1372 D m)

@[reducible] noncomputable def ec81416_5232_1_1411 :
    Nat → Nat → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 253529999153063918850168632116900) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 253529999153063918850168632116900) ec81416_5232_1_270) :=
  fun (D J : Nat) (c m : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 253529999153063918850168632116900) ec81416_5232_1_270 (ec81416_5232_1_1126 D J c) (ec81416_5232_1_1384 D m)

@[reducible] noncomputable def ec81416_5232_1_1415 :
    Nat → Nat → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 190147469141652448771897602867300) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 190147469141652448771897602867300) ec81416_5232_1_293) :=
  fun (D J : Nat) (c m : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 190147469141652448771897602867300) ec81416_5232_1_293 (ec81416_5232_1_1126 D J c) (ec81416_5232_1_1406 D m)

@[reducible] noncomputable def ec81416_5232_1_1416 :
    Nat → Nat → Real → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 253514524902572851596731449289700) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 253514524902572851596731449289700) ec81416_5232_1_267) :=
  fun (D J : Nat) (c m k : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 253514524902572851596731449289700) ec81416_5232_1_267 (ec81416_5232_1_1267 D m k) (ec81416_5232_1_1373 D J c m k)

@[reducible] noncomputable def ec81416_5232_1_1419 :
    Nat → Nat → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 544443479398527765070345993783411435110400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 544443479398527765070345993783411435110400) ec81416_5232_1_402) :=
  fun (D J : Nat) (c m : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 544443479398527765070345993783411435110400) ec81416_5232_1_402 (ec81416_5232_1_1126 D J c) (ec81416_5232_1_1410 D m)

@[reducible] noncomputable def ec81416_5232_1_1423 :
    Nat → Nat → Real → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 253529999153063918850168632116900) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 253529999153063918850168632116900) ec81416_5232_1_357) :=
  fun (D J : Nat) (c m k : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 253529999153063918850168632116900) ec81416_5232_1_357 (ec81416_5232_1_1132 k) (ec81416_5232_1_1411 D J c m)

@[reducible] noncomputable def ec81416_5232_1_1430 :
    Nat → Nat → Real → Real → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 253514524902572851596731449289700) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 253514524902572851596731449289700) ec81416_5232_1_335) :=
  fun (D J : Nat) (c i m k : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 253514524902572851596731449289700) ec81416_5232_1_335 (ec81416_5232_1_1124 i) (ec81416_5232_1_1416 D J c m k)

@[reducible] noncomputable def ec81416_5232_1_1431 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 58153724815590056542583403203723264000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 58153724815590056542583403203723264000) ec81416_5232_1_383) :=
  fun (D : Nat) (m : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 58153724815590056542583403203723264000) ec81416_5232_1_383 (ec81416_5232_1_1198 m) (ec81416_5232_1_1409 D m)

@[reducible] noncomputable def ec81416_5232_1_1432 :
    Nat → Nat → Real → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 190147469141652448771897602867300) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 190147469141652448771897602867300) ec81416_5232_1_370) :=
  fun (D J : Nat) (c m k : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 190147469141652448771897602867300) ec81416_5232_1_370 (ec81416_5232_1_1132 k) (ec81416_5232_1_1415 D J c m)

@[reducible] noncomputable def ec81416_5232_1_1436 :
    Nat → Nat → Real → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 544443479398527765070345993783411435110400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 544443479398527765070345993783411435110400) ec81416_5232_1_431) :=
  fun (D J : Nat) (c i m : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 544443479398527765070345993783411435110400) ec81416_5232_1_431 (ec81416_5232_1_1149 i) (ec81416_5232_1_1419 D J c m)

@[reducible] noncomputable def ec81416_5232_1_1442 :
    Nat → Nat → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 58153724815590056542583403203723264000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 58153724815590056542583403203723264000) ec81416_5232_1_415) :=
  fun (D J : Nat) (c m : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 58153724815590056542583403203723264000) ec81416_5232_1_415 (ec81416_5232_1_1126 D J c) (ec81416_5232_1_1431 D m)

@[reducible] noncomputable def ec81416_5232_1_1443 :
    Nat → Nat → Real → Real → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 253514524902572851596731449289700) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 253514524902572851596731449289700) ec81416_5232_1_388) :=
  fun (D J : Nat) (c i m k : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 253514524902572851596731449289700) ec81416_5232_1_388 (ec81416_5232_1_1149 i) (ec81416_5232_1_1430 D J c i m k)

@[reducible] noncomputable def ec81416_5232_1_1446 :
    Nat → Nat → Real → Real → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 253514524902572851596731449289700) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 253514524902572851596731449289700) ec81416_5232_1_417) :=
  fun (D J : Nat) (c i m k : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 253514524902572851596731449289700) ec81416_5232_1_417 ec81416_5232_1_51 (ec81416_5232_1_1443 D J c i m k)

@[reducible] noncomputable def ec81416_5232_1_1448 :
    Nat → Nat → Real → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 544443479398527765070345993783411435110400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 544443479398527765070345993783411435110400) ec81416_5232_1_449) :=
  fun (D J : Nat) (c i m : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 544443479398527765070345993783411435110400) ec81416_5232_1_449 (ec81416_5232_1_1172 i) (ec81416_5232_1_1436 D J c i m)

@[reducible] noncomputable def ec81416_5232_1_1449 :
    Nat → Nat → Real → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 253529999153063918850168632116900) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 253529999153063918850168632116900) ec81416_5232_1_391) :=
  fun (D J : Nat) (c m k : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 253529999153063918850168632116900) ec81416_5232_1_391 (ec81416_5232_1_1267 D m k) (ec81416_5232_1_1423 D J c m k)

@[reducible] noncomputable def ec81416_5232_1_1450 :
    Nat → Nat → Real → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 58153724815590056542583403203723264000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 58153724815590056542583403203723264000) ec81416_5232_1_451) :=
  fun (D J : Nat) (c i m : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 58153724815590056542583403203723264000) ec81416_5232_1_451 (ec81416_5232_1_1149 i) (ec81416_5232_1_1442 D J c m)

@[reducible] noncomputable def ec81416_5232_1_1453 :
    Nat → Nat → Real → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 190147469141652448771897602867300) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 190147469141652448771897602867300) ec81416_5232_1_390) :=
  fun (D J : Nat) (c m k : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 190147469141652448771897602867300) ec81416_5232_1_390 (ec81416_5232_1_1267 D m k) (ec81416_5232_1_1432 D J c m k)

@[reducible] noncomputable def ec81416_5232_1_1454 :
    Nat → Nat → Real → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 544443479398527765070345993783411435110400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 544443479398527765070345993783411435110400) ec81416_5232_1_463) :=
  fun (D J : Nat) (c i m : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 544443479398527765070345993783411435110400) ec81416_5232_1_463 (ec81416_5232_1_49 J) (ec81416_5232_1_1448 D J c i m)

@[reducible] noncomputable def ec81416_5232_1_1457 :
    Nat → Nat → Real → Real → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 253514524902572851596731449289700) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 253514524902572851596731449289700) ec81416_5232_1_438) :=
  fun (D J : Nat) (c i m k : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 253514524902572851596731449289700) ec81416_5232_1_438 (ec81416_5232_1_1150 J i) (ec81416_5232_1_1446 D J c i m k)

@[reducible] noncomputable def ec81416_5232_1_1458 :
    Nat → Nat → Real → Real → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 253529999153063918850168632116900) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 253529999153063918850168632116900) ec81416_5232_1_433) :=
  fun (D J : Nat) (c i m k : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 253529999153063918850168632116900) ec81416_5232_1_433 (ec81416_5232_1_1124 i) (ec81416_5232_1_1449 D J c m k)

@[reducible] noncomputable def ec81416_5232_1_1464 :
    Nat → Nat → Real → Real → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 190147469141652448771897602867300) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 190147469141652448771897602867300) ec81416_5232_1_429) :=
  fun (D J : Nat) (c i m k : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 190147469141652448771897602867300) ec81416_5232_1_429 (ec81416_5232_1_1124 i) (ec81416_5232_1_1453 D J c m k)

@[reducible] noncomputable def ec81416_5232_1_1465 :
    Nat → Nat → Real → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 58153724815590056542583403203723264000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 58153724815590056542583403203723264000) ec81416_5232_1_461) :=
  fun (D J : Nat) (c i m : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 58153724815590056542583403203723264000) ec81416_5232_1_461 (ec81416_5232_1_1172 i) (ec81416_5232_1_1450 D J c i m)

@[reducible] noncomputable def ec81416_5232_1_1466 :
    Nat → Nat → Real → Real → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 253529999153063918850168632116900) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 253529999153063918850168632116900) ec81416_5232_1_448) :=
  fun (D J : Nat) (c i m k : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 253529999153063918850168632116900) ec81416_5232_1_448 ec81416_5232_1_51 (ec81416_5232_1_1458 D J c i m k)

@[reducible] noncomputable def ec81416_5232_1_1467 :
    Nat → Nat → Real → Real → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 190147469141652448771897602867300) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 190147469141652448771897602867300) ec81416_5232_1_452) :=
  fun (D J : Nat) (c i m k : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 190147469141652448771897602867300) ec81416_5232_1_452 ec81416_5232_1_51 (ec81416_5232_1_1464 D J c i m k)

@[reducible] noncomputable def ec81416_5232_1_1468 :
    Nat → Nat → Real → Real → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 253514524902572851596731449289700) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 253514524902572851596731449289700) ec81416_5232_1_456) :=
  fun (D J : Nat) (c i m k : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 253514524902572851596731449289700) ec81416_5232_1_456 (ec81416_5232_1_1164 J i) (ec81416_5232_1_1457 D J c i m k)

@[reducible] noncomputable def ec81416_5232_1_1469 :
    Nat → Nat → Real → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 544443479398527765070345993783411435110400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 544443479398527765070345993783411435110400) ec81416_5232_1_468) :=
  fun (D J : Nat) (c i m : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 544443479398527765070345993783411435110400) ec81416_5232_1_468 (ec81416_5232_1_1184 J i) (ec81416_5232_1_1454 D J c i m)

@[reducible] noncomputable def ec81416_5232_1_1471 :
    Nat → Nat → Real → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 58153724815590056542583403203723264000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 58153724815590056542583403203723264000) ec81416_5232_1_475) :=
  fun (D J : Nat) (c i m : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 58153724815590056542583403203723264000) ec81416_5232_1_475 (ec81416_5232_1_1150 J i) (ec81416_5232_1_1465 D J c i m)

@[reducible] noncomputable def ec81416_5232_1_1472 :
    Nat → Nat → Real → Real → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 253529999153063918850168632116900) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 253529999153063918850168632116900) ec81416_5232_1_458) :=
  fun (D J : Nat) (c i m k : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 253529999153063918850168632116900) ec81416_5232_1_458 (ec81416_5232_1_1149 i) (ec81416_5232_1_1466 D J c i m k)

@[reducible] noncomputable def ec81416_5232_1_1473 :
    Nat → Nat → Real → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 544443479398527765070345993783411435110400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 544443479398527765070345993783411435110400) ec81416_5232_1_486) :=
  fun (D J : Nat) (c i m : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 544443479398527765070345993783411435110400) ec81416_5232_1_486 (ec81416_5232_1_99 J) (ec81416_5232_1_1469 D J c i m)

@[reducible] noncomputable def ec81416_5232_1_1475 :
    Nat → Nat → Real → Real → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 190147469141652448771897602867300) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 190147469141652448771897602867300) ec81416_5232_1_459) :=
  fun (D J : Nat) (c i m k : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 190147469141652448771897602867300) ec81416_5232_1_459 (ec81416_5232_1_1149 i) (ec81416_5232_1_1467 D J c i m k)

@[reducible] noncomputable def ec81416_5232_1_1478 :
    Nat → Nat → Real → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (D J : Nat) (c i m : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 544443479398527765070345993783411435110400) ec81416_5232_1_495 (ec81416_5232_1_1473 D J c i m)

@[reducible] noncomputable def ec81416_5232_1_1490 :
    Nat → Nat → Real → Real → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 253514524902572851596731449289700) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 253514524902572851596731449289700) ec81416_5232_1_469) :=
  fun (D J : Nat) (c i m k : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 253514524902572851596731449289700) ec81416_5232_1_469 (ec81416_5232_1_1173 i m) (ec81416_5232_1_1468 D J c i m k)

@[reducible] noncomputable def ec81416_5232_1_1494 :
    Nat → Nat → Real → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 58153724815590056542583403203723264000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 58153724815590056542583403203723264000) ec81416_5232_1_482) :=
  fun (D J : Nat) (c i m : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 58153724815590056542583403203723264000) ec81416_5232_1_482 (ec81416_5232_1_1164 J i) (ec81416_5232_1_1471 D J c i m)

@[reducible] noncomputable def ec81416_5232_1_1495 :
    Nat → Nat → Real → Real → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 253529999153063918850168632116900) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 253529999153063918850168632116900) ec81416_5232_1_477) :=
  fun (D J : Nat) (c i m k : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 253529999153063918850168632116900) ec81416_5232_1_477 (ec81416_5232_1_1173 i m) (ec81416_5232_1_1472 D J c i m k)

@[reducible] noncomputable def ec81416_5232_1_1496 :
    Nat → Nat → Real → Real → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 253514524902572851596731449289700) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 253514524902572851596731449289700) ec81416_5232_1_489) :=
  fun (D J : Nat) (c i m k : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 253514524902572851596731449289700) ec81416_5232_1_489 (ec81416_5232_1_1121 m) (ec81416_5232_1_1490 D J c i m k)

@[reducible] noncomputable def ec81416_5232_1_1497 :
    Nat → Nat → Real → Real → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 190147469141652448771897602867300) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 190147469141652448771897602867300) ec81416_5232_1_474) :=
  fun (D J : Nat) (c i m k : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 190147469141652448771897602867300) ec81416_5232_1_474 (ec81416_5232_1_1173 i m) (ec81416_5232_1_1475 D J c i m k)

@[reducible] noncomputable def ec81416_5232_1_1499 :
    Nat → Nat → Real → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 58153724815590056542583403203723264000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 58153724815590056542583403203723264000) ec81416_5232_1_498) :=
  fun (D J : Nat) (c i m : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 58153724815590056542583403203723264000) ec81416_5232_1_498 (ec81416_5232_1_1121 m) (ec81416_5232_1_1494 D J c i m)

@[reducible] noncomputable def ec81416_5232_1_1501 :
    Nat → Nat → Real → Real → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 253529999153063918850168632116900) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 253529999153063918850168632116900) ec81416_5232_1_481) :=
  fun (D J : Nat) (c i m k : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 253529999153063918850168632116900) ec81416_5232_1_481 (ec81416_5232_1_1121 m) (ec81416_5232_1_1495 D J c i m k)

@[reducible] noncomputable def ec81416_5232_1_1505 :
    Nat → Nat → Real → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (D J : Nat) (c i m : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 58153724815590056542583403203723264000) ec81416_5232_1_510 (ec81416_5232_1_1499 D J c i m)

@[reducible] noncomputable def ec81416_5232_1_1508 :
    Nat → Nat → Real → Real → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 190147469141652448771897602867300) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 190147469141652448771897602867300) ec81416_5232_1_485) :=
  fun (D J : Nat) (c i m k : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 190147469141652448771897602867300) ec81416_5232_1_485 (ec81416_5232_1_1121 m) (ec81416_5232_1_1497 D J c i m k)

@[reducible] noncomputable def ec81416_5232_1_1517 :
    Nat → Nat → Real → Real → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 253514524902572851596731449289700) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 253514524902572851596731449289700) ec81416_5232_1_496) :=
  fun (D J : Nat) (c i m k : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 253514524902572851596731449289700) ec81416_5232_1_496 (ec81416_5232_1_1151 i) (ec81416_5232_1_1496 D J c i m k)

@[reducible] noncomputable def ec81416_5232_1_1520 :
    Nat → Nat → Real → Real → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 253529999153063918850168632116900) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 253529999153063918850168632116900) ec81416_5232_1_497) :=
  fun (D J : Nat) (c i m k : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 253529999153063918850168632116900) ec81416_5232_1_497 (ec81416_5232_1_1151 i) (ec81416_5232_1_1501 D J c i m k)

@[reducible] noncomputable def ec81416_5232_1_1523 :
    Nat → Nat → Real → Real → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 190147469141652448771897602867300) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 190147469141652448771897602867300) ec81416_5232_1_494) :=
  fun (D J : Nat) (c i m k : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 190147469141652448771897602867300) ec81416_5232_1_494 (ec81416_5232_1_1151 i) (ec81416_5232_1_1508 D J c i m k)

@[reducible] noncomputable def ec81416_5232_1_1525 :
    Nat → Nat → Real → Real → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 253514524902572851596731449289700) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 253514524902572851596731449289700) ec81416_5232_1_511) :=
  fun (D J : Nat) (c i m k : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 253514524902572851596731449289700) ec81416_5232_1_511 (ec81416_5232_1_1152 c k) (ec81416_5232_1_1517 D J c i m k)

@[reducible] noncomputable def ec81416_5232_1_1528 :
    Nat → Nat → Real → Real → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 253529999153063918850168632116900) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 253529999153063918850168632116900) ec81416_5232_1_509) :=
  fun (D J : Nat) (c i m k : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 253529999153063918850168632116900) ec81416_5232_1_509 (ec81416_5232_1_1152 c k) (ec81416_5232_1_1520 D J c i m k)

@[reducible] noncomputable def ec81416_5232_1_1530 :
    Nat → Nat → Real → Real → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 253514524902572851596731449289700) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 253514524902572851596731449289700) ec81416_5232_1_527) :=
  fun (D J : Nat) (c i m k : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 253514524902572851596731449289700) ec81416_5232_1_527 (ec81416_5232_1_26 c) (ec81416_5232_1_1525 D J c i m k)

@[reducible] noncomputable def ec81416_5232_1_1531 :
    Nat → Nat → Real → Real → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 190147469141652448771897602867300) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 190147469141652448771897602867300) ec81416_5232_1_516) :=
  fun (D J : Nat) (c i m k : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 190147469141652448771897602867300) ec81416_5232_1_516 (ec81416_5232_1_1152 c k) (ec81416_5232_1_1523 D J c i m k)

@[reducible] noncomputable def ec81416_5232_1_1533 :
    Nat → Nat → Real → Real → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 253529999153063918850168632116900) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 253529999153063918850168632116900) ec81416_5232_1_523) :=
  fun (D J : Nat) (c i m k : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 253529999153063918850168632116900) ec81416_5232_1_523 (ec81416_5232_1_26 c) (ec81416_5232_1_1528 D J c i m k)

@[reducible] noncomputable def ec81416_5232_1_1534 :
    Nat → Nat → Real → Real → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 253514524902572851596731449289700) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 253514524902572851596731449289700) ec81416_5232_1_560) :=
  fun (D J : Nat) (c i m k : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 253514524902572851596731449289700) ec81416_5232_1_560 (ec81416_5232_1_1118 k) (ec81416_5232_1_1530 D J c i m k)

@[reducible] noncomputable def ec81416_5232_1_1535 :
    Nat → Nat → Real → Real → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 190147469141652448771897602867300) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 190147469141652448771897602867300) ec81416_5232_1_533) :=
  fun (D J : Nat) (c i m k : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 190147469141652448771897602867300) ec81416_5232_1_533 (ec81416_5232_1_26 c) (ec81416_5232_1_1531 D J c i m k)

@[reducible] noncomputable def ec81416_5232_1_1536 :
    Nat → Nat → Real → Real → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 253529999153063918850168632116900) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 253529999153063918850168632116900) ec81416_5232_1_551) :=
  fun (D J : Nat) (c i m k : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 253529999153063918850168632116900) ec81416_5232_1_551 (ec81416_5232_1_1118 k) (ec81416_5232_1_1533 D J c i m k)

@[reducible] noncomputable def ec81416_5232_1_1538 :
    Nat → Nat → Real → Real → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 190147469141652448771897602867300) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 190147469141652448771897602867300) ec81416_5232_1_558) :=
  fun (D J : Nat) (c i m k : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 190147469141652448771897602867300) ec81416_5232_1_558 (ec81416_5232_1_1118 k) (ec81416_5232_1_1535 D J c i m k)

@[reducible] noncomputable def ec81416_5232_1_1541 :
    Nat → Nat → Real → Real → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (D J : Nat) (c i m k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 253529999153063918850168632116900) ec81416_5232_1_573 (ec81416_5232_1_1536 D J c i m k)

@[reducible] noncomputable def ec81416_5232_1_1559 :
    Nat → Nat → Real → Real → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (D J : Nat) (c i m k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 190147469141652448771897602867300) ec81416_5232_1_572 (ec81416_5232_1_1538 D J c i m k)

@[reducible] noncomputable def ec81416_5232_1_1565 :
    Nat → Nat → Real → Real → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 253514524902572851596731449289700) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 253514524902572851596731449289700) ec81416_5232_1_576) :=
  fun (D J : Nat) (c i m k : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 253514524902572851596731449289700) ec81416_5232_1_576 (ec81416_5232_1_1182 D m) (ec81416_5232_1_1534 D J c i m k)

@[reducible] noncomputable def ec81416_5232_1_1573 :
    Nat → Nat → Real → Real → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 253514524902572851596731449289700) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 253514524902572851596731449289700) ec81416_5232_1_587) :=
  fun (D J : Nat) (c i m k : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 253514524902572851596731449289700) ec81416_5232_1_587 (ec81416_5232_1_1147 k) (ec81416_5232_1_1565 D J c i m k)

@[reducible] noncomputable def ec81416_5232_1_1578 :
    Nat → Nat → Real → Real → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (D J : Nat) (c i m k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 253514524902572851596731449289700) ec81416_5232_1_617 (ec81416_5232_1_1573 D J c i m k)

@[reducible] noncomputable def ec81416_5232_1_1769 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 58153724815590056542583403203723264000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 58153724815590056542583403203723264000) ec81416_5232_1_366) :=
  fun (D : Nat) (m : Real) ↦ ec81416_5232_1_1409 D m

@[reducible] noncomputable def ec81416_5232_1_1770 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 58153724815590056542583403203723264000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 58153724815590056542583403203723264000) ec81416_5232_1_220) :=
  fun (D : Nat) (m : Real) ↦ ec81416_5232_1_1353 D m

@[reducible] noncomputable def ec81416_5232_1_1771 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (D : Nat) (m : Real) ↦ ec81416_5232_1_1281 D m

@[reducible] noncomputable def ec81416_5232_1_1773 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 253529999153063918850168632116900) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 253529999153063918850168632116900) ec81416_5232_1_42) :=
  fun (D : Nat) (m : Real) ↦ ec81416_5232_1_1203 D m

@[reducible] noncomputable def ec81416_5232_1_1774 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 544443479398527765070345993783411435110400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 544443479398527765070345993783411435110400) ec81416_5232_1_130) :=
  fun (D : Nat) (m : Real) ↦ ec81416_5232_1_1224 D m

@[reducible] noncomputable def ec81416_5232_1_1783 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (J : Nat) (i : Real) ↦ ec81416_5232_1_1301 J i

@[reducible] noncomputable def ec81416_5232_1_1790 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 73786976294838206476) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 73786976294838206476) ec81416_5232_1_82) :=
  fun (J : Nat) (i : Real) ↦ ec81416_5232_1_1320 J i

@[reducible] noncomputable def ec81416_5232_1_1793 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 73786976294838206476) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 73786976294838206476) ec81416_5232_1_21) :=
  fun (J : Nat) (i : Real) ↦ ec81416_5232_1_1218 J i

@[reducible] noncomputable def ec81416_5232_1_1802 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 544443479398527765070345993783411435110400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 544443479398527765070345993783411435110400) ec81416_5232_1_315) :=
  fun (D : Nat) (m : Real) ↦ ec81416_5232_1_1372 D m

@[reducible] noncomputable def ec81416_5232_1_1811 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (J : Nat) (i : Real) ↦ ec81416_5232_1_1364 J i

@[reducible] noncomputable def ec81416_5232_1_1812 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 47160) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 47160) ec81416_5232_1_17) :=
  fun (D : Nat) (m : Real) ↦ ec81416_5232_1_1257 D m

@[reducible] noncomputable def ec81416_5232_1_1818 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4835703278458516699086852) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278458516699086852) ec81416_5232_1_3) :=
  fun (J : Nat) (i : Real) ↦ ec81416_5232_1_1181 J i

@[reducible] noncomputable def ec81416_5232_1_1821 :
    Nat → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (D : Nat) (m k : Real) ↦ ec81416_5232_1_1396 D m k

@[reducible] noncomputable def ec81416_5232_1_1832 :
    Nat → Nat → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 190147469141652448771897602867300) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 190147469141652448771897602867300) ec81416_5232_1_293) :=
  fun (D J : Nat) (c m : Real) ↦ ec81416_5232_1_1415 D J c m

@[reducible] noncomputable def ec81416_5232_1_1834 :
    Nat → Nat → Real → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 190147469141652448771897602867300) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 190147469141652448771897602867300) ec81416_5232_1_370) :=
  fun (D J : Nat) (c m k : Real) ↦ ec81416_5232_1_1432 D J c m k

@[reducible] noncomputable def ec81416_5232_1_1835 :
    Nat → Nat → Real → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 544443479398527765070345993783411435110400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 544443479398527765070345993783411435110400) ec81416_5232_1_463) :=
  fun (D J : Nat) (c i m : Real) ↦ ec81416_5232_1_1454 D J c i m

@[reducible] noncomputable def ec81416_5232_1_1837 :
    Nat → Nat → Real → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 253529999153063918850168632116900) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 253529999153063918850168632116900) ec81416_5232_1_357) :=
  fun (D J : Nat) (c m k : Real) ↦ ec81416_5232_1_1423 D J c m k

@[reducible] noncomputable def ec81416_5232_1_1874 :
    Nat → Nat → Real → Real → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 190147469141652448771897602867300) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 190147469141652448771897602867300) ec81416_5232_1_459) :=
  fun (D J : Nat) (c i m k : Real) ↦ ec81416_5232_1_1475 D J c i m k

@[reducible] noncomputable def ec81416_5232_1_1881 :
    Nat → Nat → Real → Real → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 253514524902572851596731449289700) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 253514524902572851596731449289700) ec81416_5232_1_496) :=
  fun (D J : Nat) (c i m k : Real) ↦ ec81416_5232_1_1517 D J c i m k

@[reducible] noncomputable def ec81416_5232_1_1883 :
    Nat → Nat → Real → Real → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 190147469141652448771897602867300) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 190147469141652448771897602867300) ec81416_5232_1_474) :=
  fun (D J : Nat) (c i m k : Real) ↦ ec81416_5232_1_1497 D J c i m k

@[reducible] noncomputable def ec81416_6656_1_1 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)

@[reducible] noncomputable def ec81416_6656_1_3 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 838886920) (nat_lit 1)

@[reducible] noncomputable def ec81416_6656_1_7 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 108) (nat_lit 1)

@[reducible] noncomputable def ec81416_6656_1_9 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (nat_lit 1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (nat_lit 1)

@[reducible] noncomputable def ec81416_6656_1_10 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) (nat_lit 1)

@[reducible] noncomputable def ec81416_6656_1_12 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8307674973534829781264767890220646400) (nat_lit 1)

@[reducible] noncomputable def ec81416_6656_1_14 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) (nat_lit 1)

@[reducible] noncomputable def ec81416_6656_1_18 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12582916) (nat_lit 1)

@[reducible] noncomputable def ec81416_6656_1_19 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (nat_lit 1)

@[reducible] noncomputable def ec81416_6656_1_20 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 1) (nat_lit 2)

@[reducible] noncomputable def ec81416_6656_1_21 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 108) ec81416_6656_1_7 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 108) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 108) ec81416_6656_1_7) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 108) ec81416_6656_1_7

@[reducible] noncomputable def ec81416_6656_1_27 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec81416_6656_1_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec81416_6656_1_1) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) ec81416_6656_1_1

@[reducible] noncomputable def ec81416_6656_1_28 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 838886920) ec81416_6656_1_3

@[reducible] noncomputable def ec81416_6656_1_29 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 108) ec81416_6656_1_7

@[reducible] noncomputable def ec81416_6656_1_32 :
    (K : Type) → (ec_h0 : Field K) → (ec_h1 : @NumberField K ec_h0) → @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1 → Real :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.c K ec_h0 ec_h1 Q

@[reducible] noncomputable def ec81416_6656_1_54 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 108) ec81416_6656_1_29

@[reducible] noncomputable def ec81416_6656_1_56 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 108) ec81416_6656_1_29 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 108) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 108) ec81416_6656_1_29) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 108) ec81416_6656_1_29

@[reducible] noncomputable def ec81416_6656_1_65 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec81416_6656_1_36

@[reducible] noncomputable def ec81416_6656_1_79 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 108) ec81416_6656_1_54 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 108) ec81416_6656_1_54

@[reducible] noncomputable def ec81416_6656_1_112 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12582916) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12582916) (nat_lit 1) ec81416_6656_1_36 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12582916))

@[reducible] noncomputable def ec81416_6656_1_113 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4194308) (nat_lit 1) ec81416_6656_1_36 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4194308))

@[reducible] noncomputable def ec81416_6656_1_114 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 108) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 108) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 108) (nat_lit 1) ec81416_6656_1_36 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 108))

@[reducible] noncomputable def ec81416_6656_1_117 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) (nat_lit 1) ec81416_6656_1_36 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680))

@[reducible] noncomputable def ec81416_6656_1_120 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 838886920) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 838886920) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 838886920) (nat_lit 1) ec81416_6656_1_36 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 838886920))

@[reducible] noncomputable def ec81416_6656_1_130 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83886200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83886200) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 83886200) (nat_lit 1) ec81416_6656_1_36 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 83886200))

@[reducible] noncomputable def ec81416_6656_1_131 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8307674973534829781264767890220646400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8307674973534829781264767890220646400) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8307674973534829781264767890220646400) (nat_lit 1) ec81416_6656_1_36 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8307674973534829781264767890220646400))

@[reducible] noncomputable def ec81416_6656_1_134 :
    (K : Type) → (ec_h0 : Field K) → (ec_h1 : @NumberField K ec_h0) → @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1 → Real → Real :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec81416_6656_1_60 (ec81416_6656_1_32 K ec_h0 ec_h1 Q)

@[reducible] noncomputable def ec81416_6656_1_147 :
    (K : Type) → (ec_h0 : Field K) → (ec_h1 : @NumberField K ec_h0) → @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1 → Real → Real :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (C : Real) ↦ @HSub.hSub Real Real Real (@instHSub Real Real.instSub) C (ec81416_6656_1_32 K ec_h0 ec_h1 Q)

@[reducible] noncomputable def ec81416_6656_1_153 :
    (K : Type) → (ec_h0 : Field K) → (ec_h1 : @NumberField K ec_h0) → @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1 → Real → Real :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (C : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec81416_6656_1_147 K ec_h0 ec_h1 Q C)

@[reducible] noncomputable def ec81416_6656_1_161 :
    (K : Type) → (ec_h0 : Field K) → (ec_h1 : @NumberField K ec_h0) → @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1 → Real → Real :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (C : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec81416_6656_1_153 K ec_h0 ec_h1 Q C)

@[reducible] noncomputable def ec81416_6656_1_164 :
    (K : Type) → (ec_h0 : Field K) → (ec_h1 : @NumberField K ec_h0) → @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1 → Real → Real :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (C : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) (ec81416_6656_1_153 K ec_h0 ec_h1 Q C)

@[reducible] noncomputable def ec81416_6656_1_171 :
    (K : Type) → (ec_h0 : Field K) → (ec_h1 : @NumberField K ec_h0) → @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1 → Real :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec81416_6656_1_134 K ec_h0 ec_h1 Q ec81416_6656_1_36

@[reducible] noncomputable def ec81416_6656_1_178 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 108) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 108) ec81416_6656_1_7) :=
  ec81416_6656_1_21 ec81416_6656_1_19 ec81416_6656_1_114

@[reducible] noncomputable def ec81416_6656_1_181 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec81416_6656_1_173

@[reducible] noncomputable def ec81416_6656_1_188 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 838886920) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 838886920) ec81416_6656_1_3) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 838886920) ec81416_6656_1_3 ec81416_6656_1_65 ec81416_6656_1_120

@[reducible] noncomputable def ec81416_6656_1_203 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 108) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 108) ec81416_6656_1_29) :=
  ec81416_6656_1_56 ec81416_6656_1_20 ec81416_6656_1_178

@[reducible] noncomputable def ec81416_6656_1_216 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12582916) ec81416_6656_1_18) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12582916) ec81416_6656_1_18 ec81416_6656_1_173 ec81416_6656_1_112

@[reducible] noncomputable def ec81416_6656_1_218 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8307674973534829781264767890220646400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8307674973534829781264767890220646400) ec81416_6656_1_12) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8307674973534829781264767890220646400) ec81416_6656_1_12 ec81416_6656_1_181 ec81416_6656_1_131

@[reducible] noncomputable def ec81416_6656_1_220 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) ec81416_6656_1_10) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) ec81416_6656_1_10 ec81416_6656_1_181 ec81416_6656_1_117

@[reducible] noncomputable def ec81416_6656_1_221 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 108) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 108) ec81416_6656_1_7) :=
  ec81416_6656_1_21 ec81416_6656_1_181 ec81416_6656_1_114

@[reducible] noncomputable def ec81416_6656_1_252 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 108) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 108) ec81416_6656_1_29) :=
  ec81416_6656_1_56 ec81416_6656_1_19 ec81416_6656_1_221

@[reducible] noncomputable def ec81416_6656_1_277 :
    (K : Type) → (ec_h0 : Field K) → (ec_h1 : @NumberField K ec_h0) → @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1 → Real :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec81416_6656_1_102 (ec81416_6656_1_60 ec81416_6656_1_173 (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.C K ec_h0 ec_h1 Q)) (Real.log ec81416_6656_1_173)

@[reducible] noncomputable def ec81416_6656_1_281 :
    (K : Type) → (ec_h0 : Field K) → (ec_h1 : @NumberField K ec_h0) → @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1 → Real :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) (ec81416_6656_1_277 K ec_h0 ec_h1 Q)

@[reducible] noncomputable def ec81416_6656_1_300 :
    (K : Type) → (ec_h0 : Field K) → (ec_h1 : @NumberField K ec_h0) → @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1 → Real → Real :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (C : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelope (ec81416_6656_1_281 K ec_h0 ec_h1 Q) (ec81416_6656_1_164 K ec_h0 ec_h1 Q C)

@[reducible] noncomputable def ec81416_6656_1_312 :
    (K : Type) → (ec_h0 : Field K) → (ec_h1 : @NumberField K ec_h0) → @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1 → Real → Real :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (C : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelope ec81416_6656_1_202 (ec81416_6656_1_300 K ec_h0 ec_h1 Q C)

end OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Label_Read
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.instCoeFunForallPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Finite additive reads

A read on a list of
polytopes replaces each label (indexing the summation giving the
tensor) with labels including shares of the signal; the share `i` is
copied to the `i`th polytope.

Here the finite nonempty list is indexed by an arbitrary finite
nonempty type and each polytope represented by a finite list of
sites (adjoin 0 and take convex hull). We also allow vector signals
via direct product groups.
-/

section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open OAI.NumberTheory.Transcendence.Tensor

variable {ι E G K : Type}

namespace Price
variable [Field K] {v : AbsoluteValue K ℝ}

/-- Baseline of a read. -/
def baseline [Finite ι] (p : PlanePrice v) (G : Type) [AddCommGroup G] [Finite G]
    (s : ι → Finset Plane) : ℝ :=
  p.center ((⊥ : View Plane Unit).read (fun _ => (0 : G)) s)

/-- Increment minus baseline for centered contexts. -/
def maskCost [Finite ι] [Finite E] [AddCommGroup G] [Finite G]
    (p : PlanePrice v) (V : View Plane E) (x : E → G) (s : ι → Finset Plane) : ℝ :=
  p.center (V.read x s) - p.center V - p.baseline G s

end Price
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Pressure_PL_Cvx
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Convex decomposition and recession

Every PL function is a difference of convex PL functions (finite maxima of affine
pairs), hence also a finite minimum of convex PL functions. A positively homogeneous
`f` admits such decompositions with all functions positively homogeneous; to see this we
define recession (`f` at infinity) by replacing each pair by its linear part.
-/

section
noncomputable section

open OAI.NumberTheory.Transcendence.Tensor
open scoped RealInnerProductSpace

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

namespace PL
variable {ι : Type*} {f g : PL} {a : ℝ}

namespace Homog

lemma smul (hf : f.Homog) (a : ℝ) : (a • f).Homog := by
  intro c hc P; simp only [smul_apply, hf c hc] <;> ring

end Homog

/-! ### Recession -/

open Filter Topology

end PL
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Tensor_Layout_Restrictions
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Restrictions

Pure tensors are closed under local pullback, pointwise multiplication, and
contraction (summing out variables of a product layout). These give a
calculus of restrictions on finite formats.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Layout

variable {S S' X Y Z X' Y' I K K' : Type}
variable {L : Layout S X} {M : Layout S Y} {N : Layout S Z}
variable {T T' : X → K} {U : Y → K} {V : Z → K}

section Monoid
variable [CommMonoid K]

theorem Pure.hom [CommMonoid K'] {F : Type*} [FunLike F K K'] [MonoidHomClass F K K']
    (h : L.Pure T) (f : F) :
    L.Pure (fun x => f (T x)) := by
  obtain ⟨s,c,g,hg,e⟩ := h
  exact ⟨s, f c, fun i x => f (g i x), fun i => (hg i).then_apply f,
    fun x => by simp only [e, map_mul, _root_.map_prod]⟩

end Monoid

/-! ## Restriction calculus -/

/-! ## Multiplexing restrictions -/

end OAI.NumberTheory.Transcendence.Tensor.Layout
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Price_Basic
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_layout_encode _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.rel_view _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.separates_view _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.supp_view
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Elementary price operations

Basic reasoning with prices that does not need the direct sum law.
In particular, variable reindexing and n-ary tensor products.
-/

section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open OAI.NumberTheory.Transcendence.Tensor
open scoped Classical

variable {S K X Y Z : Type} [Field K] {v : AbsoluteValue K ℝ}

lemma trivAV_eq_one {x : K} (hx : x ≠ 0) : trivAV K x = 1 := ite_eq_right hx

namespace FlexPrice

variable (P : FlexPrice S v)

section

variable [Finite X] [Finite Y]

@[simp]
lemma val_zero (L : Layout S X) : P.val L 0 = ⊥ := P.val_eq_bot.mpr rfl

@[simp]
lemma real_zero (L : Layout S X) : P.real L 0 = 0 := by simp [real]

end

end FlexPrice

end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Price_ProductFormula
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Arithmetic price interface

## Main definitions

* `ColdPrice.ProductFormula` is the product formula property for one cold price
  over the algebraic closure. The main existence theorem of this
  chapter produces such a price.
* `Price.LocalProductFormula` is an intermediate existence statement for finite
  number fields inside `ℂ` containing `i`.

## Comparison to the TeX

See r:input. As in the TeX the cold price is chosen once for all tensors.
Here the product formula property is stated in a *strengthened* form: the thermal
samples too are over the algebraic closure, and the estimate directly
references samples rather than a supremum. Samples can depend on every
parameter of the estimate, in particular the test tensor; but then
satisfy a uniform condition (upper bound by the cold price on every
locally integral tensor).

Two presentational differences:

* Explicit field embeddings into the algebraic closure, rather than
  working with literal subfields;
* Only **integral** test tensors, truncated to **finite** sums.

This suffices. Indeed, the form with genuinely infinite sums and arbitrary
tensors reduces to it by monotone convergence and clearing denominators.
-/

section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open OAI.NumberTheory.Transcendence Tensor Arith
open NumberField

variable {K : Type} [Field K] [NumberField K]

variable {A : Type} [Field A]

namespace ColdPrice

/-- Product formula for every number field. -/
def ProductFormula (H : ColdPrice A) : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] (i : F →+* A), ProductFormulaAt H i

end ColdPrice

end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Price_Height_Spec
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.instCoeFunForallPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instAlgebra _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Arithmetic obstruction: height inequality for finite places

This is the non-thermal intermediate claim used in deriving the
product-formula price. Informally, along tensor powers, errors of
strictly cheaper price can be ignored in the product formula (with
archimedean Euclidean norms of the given tensor itself, at all
infinite places of the field).
-/

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open OAI.NumberTheory.Transcendence Tensor Arith
open Filter

/-- Height obstruction at finite places. `a v` bounds, per tensor
factor, log size of the given tensor power at `v` modulo cheaper
tensors, with a saving `δ` per factor in price. -/
def ColdPrice.height
    {K : Type} [Field K] [NumberField K] (H : ColdPrice K) : Prop :=
  ∀ {X : Type} [Finite X] (L : Layout Plane X) {T : X → K},
    T ≠ 0 → (∀ x, IsIntegral ℤ (T x)) →
    ∀ (s : Finset (FinPlace K)) (a : s → ℝ) {δ : ℝ}, 0 < δ →
    (∃ᶠ n : ℕ in atTop,
      ∀ v : s, ∃ Z, H.val (L.pow n) Z ≤ ↑((n : ℝ) * (H.real L T - δ)) ∧
        ∀ x, v.val.abv ((tpow T n - Z) x) ≤ Real.exp (n * a v)) →
    0 ≤ (∑ v : s, v.val.place.weight * a v) + Price.arch T

/-- This cold price admits the usual TP upper bound (convenient for
access to results phrased for TP). TP uses log base 2. -/
def ColdPrice.tpUpper {K : Subfield ℂ} (H : ColdPrice K) : Prop :=
  ∀ {X : Type} [Finite X] {L : Layout Plane X} {T : X → K} {p : ℝ},
    TP L (K.subtype ∘ T) p → H.val L T ≤ ↑(p * Real.log 2)

end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Price_Restrict
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.instCoeFunForallPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Tent.mask_headProfile _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.coe_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.coe_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.hull_singleton _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_seg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_at_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_seg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.zero_mem _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Graded.degreeView_rel _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Low.dest_comap _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.profile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.scale_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.shift_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.sideProfile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.const_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.evalLat_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.evalLinear_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finInf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finSup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.inf'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.inf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.mk_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.neg_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.nsmul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.preScale_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.rescale_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.smul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sub_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sum_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sup'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.zsmul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.add_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.apply_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.evalLinear_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.mk_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.neg_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.neg_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.pl_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.prodIso_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.prodIso_symm_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.rescale_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.siteLinear_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.smul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.smul_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sub_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sub_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sum_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sum_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.zero_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.finset_inf'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.inf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.sup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_layout_encode _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_read _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_withLows _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.supp_layout _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.axis_inner _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.inner_axis _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.rel_view _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.separates_view _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.supp_view
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Field restriction of prices
-/

section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open OAI.NumberTheory.Transcendence.Tensor

variable {S K A X : Type} [Field K] [Field A] {W : Finset S → ℝ}
    {v : AbsoluteValue A ℝ} {w : AbsoluteValue K ℝ}

/-- Restriction along any valuation-preserving field embedding. -/
def Price.restrict (P : Price W v) (i : K →+* A)
    (h : ∀ x, v (i x) = w x) : Price W w where
  width_nonneg := P.width_nonneg
  width_singleton := P.width_singleton
  val L T := P.val L (i ∘ T)
  ultra x y := by
    simp only [← h, map_add]
    exact P.ultra _ _
  val_eq_bot := by simp [P.val_eq_bot, funext_iff]
  val_tmul L M T U := by
    rw [show i ∘ tmul T U = tmul (i ∘ T) (i ∘ U) from funext fun _ => map_mul i _ _,
      P.val_tmul]
  val_smul L c T := by
    rw [show i ∘ (c • T) = i c • (i ∘ T) from funext fun _ => map_mul i _ _,
      P.val_smul, h]
  mono_kernel hf hi hTU :=
    P.mono_kernel (hf.hom i) (fun a => (h _).le.trans (hi a)) (by simp [hTU])
  direct := by
    intro X I _ _ s L T hs hL hT
    rw [show i ∘ (∑ j, T j) = ∑ j, i ∘ T j from funext (by simp)]
    apply P.direct hs hL
    intro a ha j k x y e hx hy
    exact hT a ha j k x y e (by simpa using hx) (by simpa using hy)

/-- Restriction of a cold price to any subfield. -/
def ColdPrice.restrict (P : ColdPrice A) (i : K →+* A) : ColdPrice K where
  toPrice := P.toPrice.restrict i (by
    intro x
    by_cases hx : x = 0
    · simp [hx]
    · rw [trivAV_eq_one ((map_ne_zero_iff i i.injective).mpr hx), trivAV_eq_one hx])
  hom L T _ ha := P.hom L (i ∘ T) ha

end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Read_Profile
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Finite-read profiles

A profile is a nonnegative homogeneous PL function on the plane of momenta;
it specifies the directional depth requested in a read.
-/

section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open OAI.NumberTheory.Transcendence.Tensor

namespace Profile

variable (f g : Profile) (p : Plane)

/-- Scale a profile; negative scales are treated as zero. -/
def scale (a : ℝ) (f : Profile) : Profile :=
  ⟨max a 0 • f.toPL, f.homog.smul _, fun p =>
    mul_nonneg (le_max_right a 0) (f.apply_nonneg p)⟩

end Profile

end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Read_Mask
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Tent.mask_headProfile _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.coe_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Graded.degreeView_rel _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Low.dest_comap _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.profile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.scale_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.shift_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.sideProfile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finInf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finSup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_read _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_withLows
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The profile of a mask

A finite family of cells represents the minimum of their supports. A family
of finite site sets can also be used: each gives a cell by taking convex hull
with the origin.
-/

section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open OAI.NumberTheory.Transcendence.Tensor

namespace Profile

/-- Integrated depth of a profile (with respect to half arc length). -/
def mass (f : Profile) : ℝ := ∫ p, f p ∂angular

@[simp] theorem mass_zero : mass 0 = 0 := by simp [mass]

/-- Profile of a value held at a finite set of sites, and also at zero. -/
def span (s : Finset Plane) : Profile := (Cell.hull s).profile

variable {ι : Type} [Finite ι] [Nonempty ι] (s : ι → Finset Plane)

/-- Profile of the mask `s`. -/
def mask : Profile :=
  letI := Fintype.ofFinite ι
  Finset.univ.inf' Finset.univ_nonempty (fun i => span (s i))

end Profile

end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Read_Cost
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Price of a profile read

We define the normalized cost by arbitrary representing list; well-definedness
and finiteness follow from the finite-read theorem.

All contexts are implicitly centered by the `Price.center` evaluation.
-/

section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.ColdPrice

open OAI.NumberTheory.Transcendence.Tensor

variable {K E G : Type} [Field K] [AddCommGroup G] [Finite G]
variable (p : ColdPrice K)

/-- Normalized cost of reading `x` on `f` in the centered context `V`,
meaning: the price increment for one read, minus that list's baseline.
When the label type `E` is nonempty the infimum is over a singleton
set of costs (`readCost_mask`, `Profile.exists_mask`). -/
def readCost [Finite E] (V : View Plane E) (x : E → G) (f : Profile) : ℝ :=
  sInf {r | ∃ (ι : Type) (_ : Finite ι) (_ : Nonempty ι) (s : ι → Finset Plane),
    Profile.mask s = f ∧ p.maskCost V x s = r}

/-- Semantic invariant for knowledge: cost vanishes, even upon further
extension. An extension retains all information from `V`, acting on labels by
composition with any map `j`. -/
def Valid (V : View Plane E) (x : E → G) (f : Profile) : Prop :=
  ∀ ⦃E' : Type⦄ [Finite E'] [Nonempty E'] (W : View Plane E') (j : E' → E),
    V.comap j ≤ W.center →
      p.readCost W (x ∘ j) f = 0

end OAI.NumberTheory.ExtendedRiemannHypothesis.ColdPrice
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Tensor_Flat_Geometry
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.instCoeFunForallPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenUnitsCompletionCoeSubgroupSubgroup _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Width geometry for the polygon argument

We use cap steps (adapt the Euclidean tensor references, in particular
Spectral Books). At such a step we add one point `c` to a finite set,
optionally throw away some points, and achieve a width increment
exactly that for a single triangle over a pair `a,b`.

Here: to add a new point of maximal norm we can always do this,
in a controlled number of steps. Argue by a supporting line through
the new point; move along that line from first contact with the
existing hull to the new point, tracking which off-line neighbor works.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Flat

open MeasureTheory ProbabilityTheory Filter Topology
open scoped RealInnerProductSpace Classical

namespace Cap

abbrev μ := stdGaussian Plane

/-! ### Cap construction -/

end Cap

end OAI.NumberTheory.Transcendence.Tensor.Flat
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Read_FreshCost
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Exact identities for fresh reads

A read received by a fresh label gives independent diagonals. So:

* Baseline plus normalized fresh cost equals an explicit sum (total diagonal value).
* Reading `t` in the context `fresh + read s` (same value) costs exactly
  the fresh cost of `t` minus that of `s ++ t`.

For the second identity, the raw final tensor is precisely the baseline tensor
of the concatenated mask, after negating the second tuple of shares. This will
serve both in proving the baseline formula itself and in the knowledge maximum rule.
-/

section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open OAI.NumberTheory.Transcendence.Tensor

/-! ## Single share = copies -/

/-! ## Values -/

/-! ## Concatenation trick -/

namespace ColdPrice

open Profile

variable {K : Type} [Field K] (p : ColdPrice K)
variable (G : Type) [AddCommGroup G] [Finite G]
variable {ι κ : Type} [Finite ι] [Finite κ]

/-! ## Fresh reads -/

/-- Normalized cost of reading a fresh label: `G` held only at the origin. -/
def freshCost (s : ι → Finset Plane) : ℝ := p.maskCost ⊥ (id : G → G) s

end ColdPrice
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end
end


