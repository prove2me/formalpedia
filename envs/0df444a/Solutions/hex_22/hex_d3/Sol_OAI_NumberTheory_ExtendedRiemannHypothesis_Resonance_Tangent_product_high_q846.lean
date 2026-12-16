-- Prove2me | solution 1 for OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.product_high_q846
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-16T16:50:24.7745+00:00
-- url     : https://prove2.me/submissions/1a23e23c-7e3a-417a-b69d-ae4f332b36bb

import Lean
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.End
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Equiv
import Mathlib.Algebra.Ring.Prod
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Module.TransferInstance
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Real.Basic
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basic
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
import Mathlib.Order.Interval.Set.Defs
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Defs
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.MetricSpace.Lipschitz
import Definitions.hex_ba.hex_c3.Def_OAIQ846ER041
import Definitions.hex_3f.hex_54.Def_OAIQ846ER042
import Theorems.hex_5e.hex_a3.Thm_OAI_NumberTheory_ExtendedRiemannHypothesis_Resonance_Params_Bin_Retain_pin_of_near_q846
import Theorems.hex_32.hex_24.Thm_OAI_NumberTheory_ExtendedRiemannHypothesis_Resonance_Tangent_zone_pos_q846
import Theorems.hex_07.hex_7d.Thm_OAI_NumberTheory_ExtendedRiemannHypothesis_Resonance_Tangent_zone_upper_q846

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Reflection_Probes_Depth
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.rigid_neBot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instIsFiniteMeasurePlaneAngular _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Depth calculus for radial probes

Interface to the depth rules of ERH, ch. 14 (radial probes),
Definition `t:probe-def`. We expose an *algebra model* rather than a
derivation language:

* Splitting is internal to this algebra; no need to keep track of
  successive algebra extensions.
* We require splits only of genuine signals. This suffices here.
* A depth bound passed to the API can be an arbitrary function (not
  necessarily PL or nonnegative). In the semantics we implement,
  realizing `Has x f` to precision ε uses a PL witness dominating
  `f` and 0 up to ε (or the realized signal is zero). This
  allows, e.g., using crude, discontinuous lower bounds in the infimal
  convolution rule.

See the probe-cost interface and its implementation for how this is tied
to actual pressure and finite priced tensors.
-/

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Probes

open OAI.NumberTheory.Transcendence.Tensor

namespace Depth

variable {q : ℕ} {E : Type} {d : Depth q E}

variable {x y : d.A} {f g h : Plane → ℝ}

namespace Has

theorem add_same (v : d.Has x f) (w : d.Has y f) : d.Has (x + y) f := by
  simpa only [min_self] using v.add w

end Has

end Depth

end OAI.NumberTheory.ExtendedRiemannHypothesis.Probes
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

variable {x y z : Vec D n} {f g : Plane → ℝ}

namespace Deep

theorem add (hx : Deep p x f) (hy : Deep p y f) : Deep p (x + y) f :=
  fun a => (hx a).add_same (hy a)

theorem sub (hx : Deep p x f) (hy : Deep p y f) : Deep p (x - y) f :=
  fun a => (hx a).sub_same (hy a)

theorem conv {e : Plane → ℝ} (hx : Deep p x f) (hy : Deep p y g)
    (h : ∀ P Q, e (P + Q) ≤ f P + g Q) : Deep p (x * y) e := by
  intro a
  refine (hx a).mul (hy a) fun P Q => ?_
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (h P Q) p.c_pos.le

end Deep

variable {S T U : Set Plane} {P : Plane}

namespace High

theorem mul (hx : High p x S) (hy : High p y T)
    (h : ∀ P Q, P + Q ∈ U → P ∈ S ∨ Q ∈ T) : High p (x * y) U := by
  refine hx.conv hy fun P Q => ?_
  by_cases hu : P + Q ∈ U
  · rw [cap_on hu]
    rcases h P Q hu with hs | ht
    · rw [cap_on hs]
      exact le_add_of_nonneg_right cap_nonneg
    · rw [cap_on ht]
      exact le_add_of_nonneg_left cap_nonneg
  · rw [cap_off hu]
    exact add_nonneg cap_nonneg cap_nonneg

end High

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Resonance_Tangent_Split
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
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

variable (l) {i : ℕ} {x : Sig n E (ZMod q)}

variable (D)

variable {D}

namespace Ready

theorem rem_high (hx : Ready p D i x) : High p (l.rem D i x) (l.strip i) :=
  ((exists_rep l D i x).choose_spec hx).2.1

theorem high_off (hx : Ready p D i x) {b : p.Bin} (hoff : High p (lift D x) (off b)) :
    High p (l.rep D i x) (off b) :=
  ((exists_rep l D i x).choose_spec hx).2.2 b hoff

theorem rem_off (hx : Ready p D i x) {b : p.Bin} (hoff : High p (lift D x) (off b)) :
    High p (l.rem D i x) (off b) :=
  hoff.sub (hx.high_off l hoff)

/-! ## Linear relations -/

end Ready

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Resonance_Tangent_Zones
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.rigid_neBot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.instCoeFunForallPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instIsFiniteMeasurePlaneAngular _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# More estimates on tangent zones

In particular:
* Momenta within zones satisfy the fraction tolerance.
* Even the weaker pin error bound ensures a summand is in its wider strip.
* At contact points in the target, the precision margin covers the boost.
-/

section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent
open OAI.NumberTheory.Transcendence.Tensor (Plane)

variable {q : ℕ} {p : Params q} (l : Tangent p p.psi)

variable {l} {i j : ℕ} {P Q : Plane}

private theorem ec64359_2281_1_0 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B_ge q p

private theorem ec64359_2281_1_23 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (n : Nat), @Eq Bool (Nat.ble (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec64359_2281_1_4 q p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec64359_2281_1_4 q p) n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec64359_2281_1_4 q p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec64359_2281_1_4 q p) n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec64359_2281_1_4 q p) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec64359_2281_1_4 q p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec64359_2281_1_4 q p) → @LE.le Real Real.instLE (ec64359_2281_1_4 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec64359_2281_1_4 q p) n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.true (ec64359_2281_1_4 q p)

private theorem ec64359_2281_1_42 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 625) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 5) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower Bool.true (nat_lit 625) (nat_lit 4) (nat_lit 5) (@Eq.refl Bool Bool.true)

private theorem ec64359_2281_1_59 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 10000) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 2) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 625) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.true (nat_lit 10000) (nat_lit 4) (nat_lit 2) (nat_lit 625) (@Eq.refl Bool Bool.true) (@Eq.refl Bool Bool.true)

private theorem ec64359_2281_1_61 :
    @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 5) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose Bool.true (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) (@Eq.refl Bool Bool.true) (@Eq.refl Bool Bool.true)).1

private theorem ec64359_2281_1_66 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec64359_2281_1_4 q p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec64359_2281_1_4 q p) ec64359_2281_1_28)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec64359_2281_1_4 q p) ec64359_2281_1_28)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec64359_2281_1_28 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec64359_2281_1_4 q p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec64359_2281_1_4 q p) → @LE.le Real Real.instLE (ec64359_2281_1_4 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec64359_2281_1_4 q p) ec64359_2281_1_28) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ (ec64359_2281_1_23 q p ec64359_2281_1_28 (@Eq.refl Bool Bool.true)).2

private theorem ec64359_2281_1_67 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec64359_2281_1_4 q p) ec64359_2281_1_28)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec64359_2281_1_28 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec64359_2281_1_4 q p))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ (ec64359_2281_1_66 q p).2.1

private theorem ec64359_2281_1_93 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@Inv.inv Real Real.instInv (ec64359_2281_1_84 q p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec64359_2281_1_84 q p)))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec64359_2281_1_84 q p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec64359_2281_1_84 q p))) (And (@LT.lt Real Real.instLT (ec64359_2281_1_84 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@Inv.inv Real Real.instInv (ec64359_2281_1_84 q p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec64359_2281_1_84 q p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec64359_2281_1_84 q p))) (@LE.le Real Real.instLE (ec64359_2281_1_84 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@Inv.inv Real Real.instInv (ec64359_2281_1_84 q p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.inv_rules Bool.true (ec64359_2281_1_84 q p)

private theorem ec64359_2281_1_96 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@Inv.inv Real Real.instInv (ec64359_2281_1_84 q p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec64359_2281_1_84 q p))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ (ec64359_2281_1_93 q p).1

private theorem ec64359_2281_1_124 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec64359_2281_1_98 q p)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec64359_2281_1_98 q p))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 2) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true (nat_lit 0) (ec64359_2281_1_98 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true (nat_lit 2) y) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLe Bool.true Bool.false Bool.false (nat_lit 0) (nat_lit 2) (ec64359_2281_1_98 q p)

private theorem ec64359_2281_1_128 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec64359_2281_1_81 ec64359_2281_1_25) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) Bool.false (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (nat_lit 10) ec64359_2281_1_25) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (nat_lit 1) ec64359_2281_1_25) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.pow ec64359_2281_1_81 ec64359_2281_1_25 (nat_lit 10) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))

private theorem ec64359_2281_1_136 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) ec64359_2281_1_90) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 1) ec64359_2281_1_31)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec64359_2281_1_90 ec64359_2281_1_31 Bool.false (nat_lit 1) (nat_lit 0) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.logTwo

private theorem ec64359_2281_1_204 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40004) ec64359_2281_1_26 ec64359_2281_1_202 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40004) ec64359_2281_1_26 ec64359_2281_1_202) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec64359_2281_1_26 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 40004) ec64359_2281_1_26 ec64359_2281_1_202

private theorem ec64359_2281_1_205 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40004) ec64359_2281_1_26 ec64359_2281_1_202 ec64359_2281_1_26 ec64359_2281_1_202 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 40004) ec64359_2281_1_26 ec64359_2281_1_202

private theorem ec64359_2281_1_207 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40004) ec64359_2281_1_26 ec64359_2281_1_202 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40004) ec64359_2281_1_26 ec64359_2281_1_202) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec64359_2281_1_26 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 40004) ec64359_2281_1_26 ec64359_2281_1_202

private theorem ec64359_2281_1_219 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true ec64359_2281_1_151) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 10000) (nat_lit 1)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.liftUnit Bool.true ec64359_2281_1_151 Bool.false (nat_lit 10000) (nat_lit 1) ec64359_2281_1_128

private theorem ec64359_2281_1_276 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40004) ec64359_2281_1_26 ec64359_2281_1_202 ec64359_2281_1_8 ec64359_2281_1_54 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 40004) ec64359_2281_1_26 ec64359_2281_1_202 ec64359_2281_1_8 ec64359_2281_1_151 ec64359_2281_1_54 ec64359_2281_1_205

private theorem ec64359_2281_1_290 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 72) ec64359_2281_1_50 (ec64359_2281_1_284 q p) ec64359_2281_1_50 (ec64359_2281_1_284 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 72) ec64359_2281_1_50 (ec64359_2281_1_284 q p)

private theorem ec64359_2281_1_291 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 72) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 72) ec64359_2281_1_50 (ec64359_2281_1_284 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 72) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 72) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 72) ec64359_2281_1_50 (ec64359_2281_1_284 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec64359_2281_1_50 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 72) ec64359_2281_1_50 (ec64359_2281_1_284 q p)

private theorem ec64359_2281_1_292 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 72) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 72) ec64359_2281_1_50 (ec64359_2281_1_284 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 72) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 72) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 72) ec64359_2281_1_50 (ec64359_2281_1_284 q p) d t :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 72) ec64359_2281_1_50 (ec64359_2281_1_284 q p)

private theorem ec64359_2281_1_294 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 72) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 72) ec64359_2281_1_50 (ec64359_2281_1_284 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 72) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 72) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 72) ec64359_2281_1_50 (ec64359_2281_1_284 q p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec64359_2281_1_50 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 72) ec64359_2281_1_50 (ec64359_2281_1_284 q p)

private theorem ec64359_2281_1_295 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_2281_1_293 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_2281_1_293 q p) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_2281_1_293 q p) (Nat.add k l) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec64359_2281_1_293 q p)

private theorem ec64359_2281_1_296 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_2281_1_293 q p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_2281_1_293 q p) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_2281_1_293 q p) (Nat.add k l) (Bool.or s t) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec64359_2281_1_293 q p)

private theorem ec64359_2281_1_297 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_2281_1_293 q p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_2281_1_293 q p) (Nat.mul (Nat.succ n) k) s :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec64359_2281_1_293 q p)

private theorem ec64359_2281_1_298 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_2281_1_293 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_2281_1_293 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec64359_2281_1_293 q p)

private theorem ec64359_2281_1_310 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 50640) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 50640) ec64359_2281_1_106 (ec64359_2281_1_309 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 50640) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 50640) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 50640) ec64359_2281_1_106 (ec64359_2281_1_309 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec64359_2281_1_106 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 50640) ec64359_2281_1_106 (ec64359_2281_1_309 q p)

private theorem ec64359_2281_1_311 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 50640) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 50640) ec64359_2281_1_106 (ec64359_2281_1_309 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 50640) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 50640) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 50640) ec64359_2281_1_106 (ec64359_2281_1_309 q p) d t :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 50640) ec64359_2281_1_106 (ec64359_2281_1_309 q p)

private theorem ec64359_2281_1_312 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 29936) ec64359_2281_1_111 (ec64359_2281_1_308 q p) ec64359_2281_1_111 (ec64359_2281_1_308 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 29936) ec64359_2281_1_111 (ec64359_2281_1_308 q p)

private theorem ec64359_2281_1_313 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 50640) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 50640) ec64359_2281_1_106 (ec64359_2281_1_309 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 50640) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 50640) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 50640) ec64359_2281_1_106 (ec64359_2281_1_309 q p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec64359_2281_1_106 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 50640) ec64359_2281_1_106 (ec64359_2281_1_309 q p)

private theorem ec64359_2281_1_314 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 29936) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 29936) ec64359_2281_1_111 (ec64359_2281_1_308 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29936) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 29936) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29936) ec64359_2281_1_111 (ec64359_2281_1_308 q p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec64359_2281_1_111 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 29936) ec64359_2281_1_111 (ec64359_2281_1_308 q p)

private theorem ec64359_2281_1_316 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 50640) ec64359_2281_1_106 (ec64359_2281_1_309 q p) ec64359_2281_1_106 (ec64359_2281_1_309 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 50640) ec64359_2281_1_106 (ec64359_2281_1_309 q p)

private theorem ec64359_2281_1_317 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 29936) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 29936) ec64359_2281_1_111 (ec64359_2281_1_308 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29936) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 29936) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 29936) ec64359_2281_1_111 (ec64359_2281_1_308 q p) d t :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 29936) ec64359_2281_1_111 (ec64359_2281_1_308 q p)

private theorem ec64359_2281_1_319 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 29936) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 29936) ec64359_2281_1_111 (ec64359_2281_1_308 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29936) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 29936) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29936) ec64359_2281_1_111 (ec64359_2281_1_308 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec64359_2281_1_111 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 29936) ec64359_2281_1_111 (ec64359_2281_1_308 q p)

private theorem ec64359_2281_1_320 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_2281_1_315 q p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_2281_1_315 q p) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_2281_1_315 q p) (Nat.add k l) (Bool.or s t) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec64359_2281_1_315 q p)

private theorem ec64359_2281_1_321 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_2281_1_315 q p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_2281_1_315 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec64359_2281_1_315 q p)

private theorem ec64359_2281_1_322 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_2281_1_318 q p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_2281_1_318 q p) (Nat.mul (Nat.succ n) k) s :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec64359_2281_1_318 q p)

private theorem ec64359_2281_1_323 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_2281_1_318 q p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_2281_1_318 q p) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_2281_1_318 q p) (Nat.add k l) (Bool.or s t) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec64359_2281_1_318 q p)

private theorem ec64359_2281_1_324 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_2281_1_318 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_2281_1_318 q p) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_2281_1_318 q p) (Nat.add k l) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec64359_2281_1_318 q p)

private theorem ec64359_2281_1_325 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_2281_1_315 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_2281_1_315 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec64359_2281_1_315 q p)

private theorem ec64359_2281_1_326 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_2281_1_315 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_2281_1_315 q p) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_2281_1_315 q p) (Nat.add k l) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec64359_2281_1_315 q p)

private theorem ec64359_2281_1_327 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_2281_1_318 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_2281_1_318 q p) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_2281_1_318 q p) (Nat.add k l) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec64359_2281_1_318 q p)

private theorem ec64359_2281_1_328 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_2281_1_318 q p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_2281_1_318 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec64359_2281_1_318 q p)

private theorem ec64359_2281_1_329 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_2281_1_318 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_2281_1_318 q p) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_2281_1_318 q p) (Nat.add k l) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec64359_2281_1_318 q p)

private theorem ec64359_2281_1_330 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_2281_1_318 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_2281_1_318 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec64359_2281_1_318 q p)

private theorem ec64359_2281_1_331 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_2281_1_315 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_2281_1_315 q p) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_2281_1_315 q p) (Nat.add k l) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec64359_2281_1_315 q p)

private theorem ec64359_2281_1_332 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_2281_1_315 q p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_2281_1_315 q p) (Nat.mul (Nat.succ n) k) s :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec64359_2281_1_315 q p)

private theorem ec64359_2281_1_333 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_2281_1_315 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_2281_1_315 q p) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_2281_1_315 q p) (Nat.add k l) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec64359_2281_1_315 q p)

private theorem ec64359_2281_1_338 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 72) ec64359_2281_1_50 (ec64359_2281_1_284 q p) ec64359_2281_1_45 (ec64359_2281_1_279 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_2281_1_292 q p ec64359_2281_1_45 (ec64359_2281_1_104 q p) (ec64359_2281_1_279 q p) (ec64359_2281_1_290 q p)

private theorem ec64359_2281_1_340 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 72) ec64359_2281_1_50 (ec64359_2281_1_284 q p) ec64359_2281_1_36 (ec64359_2281_1_271 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_2281_1_292 q p ec64359_2281_1_36 (ec64359_2281_1_97 q p) (ec64359_2281_1_271 q p) (ec64359_2281_1_338 q p)

private theorem ec64359_2281_1_341 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 29936) ec64359_2281_1_111 (ec64359_2281_1_308 q p) ec64359_2281_1_101 (ec64359_2281_1_305 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_2281_1_317 q p ec64359_2281_1_101 (ec64359_2281_1_108 q p) (ec64359_2281_1_305 q p) (ec64359_2281_1_312 q p)

private theorem ec64359_2281_1_342 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 50640) ec64359_2281_1_106 (ec64359_2281_1_309 q p) ec64359_2281_1_99 (ec64359_2281_1_304 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_2281_1_311 q p ec64359_2281_1_99 (ec64359_2281_1_108 q p) (ec64359_2281_1_304 q p) (ec64359_2281_1_316 q p)

private theorem ec64359_2281_1_343 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 72) ec64359_2281_1_50 (ec64359_2281_1_284 q p)) (ec64359_2281_1_98 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec64359_2281_1_50 ec64359_2281_1_21) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_2281_1_294 q p ec64359_2281_1_21 (ec64359_2281_1_98 q p) (ec64359_2281_1_263 q p) (ec64359_2281_1_340 q p)

private theorem ec64359_2281_1_344 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 72) ec64359_2281_1_50 (ec64359_2281_1_284 q p) ec64359_2281_1_21 (ec64359_2281_1_263 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_2281_1_292 q p ec64359_2281_1_21 (ec64359_2281_1_98 q p) (ec64359_2281_1_263 q p) (ec64359_2281_1_340 q p)

private theorem ec64359_2281_1_345 :
    @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec64359_2281_1_151 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 40004) ec64359_2281_1_26 ec64359_2281_1_202 (Nat.add ec64359_2281_1_58 ec64359_2281_1_80) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec64359_2281_1_151 (nat_lit 0) (ec64359_2281_1_33 ec64359_2281_1_8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec64359_2281_1_206) (ec64359_2281_1_207 ec64359_2281_1_8 ec64359_2281_1_151 ec64359_2281_1_54 ec64359_2281_1_205) (nat_lit 0) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec64359_2281_1_206 ec64359_2281_1_58 ec64359_2281_1_80 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec64359_2281_1_206 ec64359_2281_1_44 Bool.true (nat_lit 9999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec64359_2281_1_206 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec64359_2281_1_31 (nat_lit 0) ec64359_2281_1_37 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec64359_2281_1_206) (ec64359_2281_1_204 (nat_lit 1) ec64359_2281_1_31 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40004)) ec64359_2281_1_276) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec64359_2281_1_206 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) ec64359_2281_1_31) ec64359_2281_1_151 ec64359_2281_1_48 ec64359_2281_1_46 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec64359_2281_1_206 ec64359_2281_1_31 ec64359_2281_1_41 (nat_lit 10000) (ec64359_2281_1_207 (nat_lit 1) ec64359_2281_1_31 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40004)) ec64359_2281_1_276)) (ec64359_2281_1_204 ec64359_2281_1_8 ec64359_2281_1_151 ec64359_2281_1_54 ec64359_2281_1_205) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec64359_2281_1_151 ec64359_2281_1_31 Bool.false (nat_lit 10000) (nat_lit 0) ec64359_2281_1_128)))

private theorem ec64359_2281_1_346 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true ec64359_2281_1_151) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec64359_2281_1_4 q p)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.true ec64359_2281_1_151 (ec64359_2281_1_4 q p) (ec64359_2281_1_0 q p) ec64359_2281_1_345

private theorem ec64359_2281_1_347 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec64359_2281_1_84 q p)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ (ec64359_2281_1_93 q p).2.1 ((ec64359_2281_1_66 q p).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec64359_2281_1_151 (ec64359_2281_1_4 q p) ec64359_2281_1_345 (ec64359_2281_1_0 q p)))

private theorem ec64359_2281_1_348 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 72) ec64359_2281_1_50 (ec64359_2281_1_284 q p) ec64359_2281_1_6 (ec64359_2281_1_191 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_2281_1_292 q p ec64359_2281_1_6 (ec64359_2281_1_211 q p) (ec64359_2281_1_191 q p) (ec64359_2281_1_344 q p)

private theorem ec64359_2281_1_349 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 50640) ec64359_2281_1_106 (ec64359_2281_1_309 q p) ec64359_2281_1_91 (ec64359_2281_1_302 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_2281_1_311 q p ec64359_2281_1_91 ec64359_2281_1_18 (ec64359_2281_1_302 q p) (ec64359_2281_1_342 q p)

private theorem ec64359_2281_1_350 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 29936) ec64359_2281_1_111 (ec64359_2281_1_308 q p) ec64359_2281_1_89 (ec64359_2281_1_303 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_2281_1_317 q p ec64359_2281_1_89 ec64359_2281_1_18 (ec64359_2281_1_303 q p) (ec64359_2281_1_341 q p)

private theorem ec64359_2281_1_351 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 50640) ec64359_2281_1_106 (ec64359_2281_1_309 q p) ec64359_2281_1_83 (ec64359_2281_1_286 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_2281_1_311 q p ec64359_2281_1_83 ec64359_2281_1_158 (ec64359_2281_1_286 q p) (ec64359_2281_1_349 q p)

private theorem ec64359_2281_1_352 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 29936) ec64359_2281_1_111 (ec64359_2281_1_308 q p) ec64359_2281_1_78 (ec64359_2281_1_285 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_2281_1_317 q p ec64359_2281_1_78 ec64359_2281_1_158 (ec64359_2281_1_285 q p) (ec64359_2281_1_350 q p)

private theorem ec64359_2281_1_353 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29936) ec64359_2281_1_111 (ec64359_2281_1_308 q p)) (ec64359_2281_1_22 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec64359_2281_1_111 ec64359_2281_1_77) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_2281_1_314 q p ec64359_2281_1_77 (ec64359_2281_1_22 q p) (ec64359_2281_1_282 q p) (ec64359_2281_1_352 q p)

private theorem ec64359_2281_1_354 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 50640) ec64359_2281_1_106 (ec64359_2281_1_309 q p)) (ec64359_2281_1_22 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec64359_2281_1_106 ec64359_2281_1_75) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_2281_1_313 q p ec64359_2281_1_75 (ec64359_2281_1_22 q p) (ec64359_2281_1_281 q p) (ec64359_2281_1_351 q p)

private theorem ec64359_2281_1_355 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 50640) ec64359_2281_1_106 (ec64359_2281_1_309 q p) ec64359_2281_1_75 (ec64359_2281_1_281 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_2281_1_311 q p ec64359_2281_1_75 (ec64359_2281_1_22 q p) (ec64359_2281_1_281 q p) (ec64359_2281_1_351 q p)

private theorem ec64359_2281_1_356 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 29936) ec64359_2281_1_111 (ec64359_2281_1_308 q p) ec64359_2281_1_77 (ec64359_2281_1_282 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_2281_1_317 q p ec64359_2281_1_77 (ec64359_2281_1_22 q p) (ec64359_2281_1_282 q p) (ec64359_2281_1_352 q p)

private theorem ec64359_2281_1_357 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 29936) ec64359_2281_1_111 (ec64359_2281_1_308 q p) ec64359_2281_1_69 (ec64359_2281_1_272 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_2281_1_317 q p ec64359_2281_1_69 (ec64359_2281_1_95 q p) (ec64359_2281_1_272 q p) (ec64359_2281_1_356 q p)

private theorem ec64359_2281_1_358 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 50640) ec64359_2281_1_106 (ec64359_2281_1_309 q p) ec64359_2281_1_70 (ec64359_2281_1_277 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_2281_1_311 q p ec64359_2281_1_70 ec64359_2281_1_15 (ec64359_2281_1_277 q p) (ec64359_2281_1_355 q p)

private theorem ec64359_2281_1_359 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 29936) ec64359_2281_1_111 (ec64359_2281_1_308 q p) ec64359_2281_1_62 (ec64359_2281_1_269 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_2281_1_317 q p ec64359_2281_1_62 ec64359_2281_1_15 (ec64359_2281_1_269 q p) (ec64359_2281_1_357 q p)

private theorem ec64359_2281_1_360 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 50640) ec64359_2281_1_106 (ec64359_2281_1_309 q p) ec64359_2281_1_64 (ec64359_2281_1_270 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_2281_1_311 q p ec64359_2281_1_64 ec64359_2281_1_90 (ec64359_2281_1_270 q p) (ec64359_2281_1_358 q p)

private theorem ec64359_2281_1_361 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 50640) ec64359_2281_1_106 (ec64359_2281_1_309 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec64359_2281_1_90) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec64359_2281_1_106 ec64359_2281_1_64) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_2281_1_310 q p ec64359_2281_1_64 ec64359_2281_1_90 (ec64359_2281_1_270 q p) (ec64359_2281_1_358 q p)

private theorem ec64359_2281_1_362 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 50640) ec64359_2281_1_106 (ec64359_2281_1_309 q p)) ec64359_2281_1_90 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec64359_2281_1_106 ec64359_2281_1_64) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_2281_1_313 q p ec64359_2281_1_64 ec64359_2281_1_90 (ec64359_2281_1_270 q p) (ec64359_2281_1_358 q p)

private theorem ec64359_2281_1_363 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 29936) ec64359_2281_1_111 (ec64359_2281_1_308 q p) ec64359_2281_1_51 (ec64359_2281_1_255 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_2281_1_317 q p ec64359_2281_1_51 (ec64359_2281_1_110 q p) (ec64359_2281_1_255 q p) (ec64359_2281_1_359 q p)

private theorem ec64359_2281_1_364 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 50640) ec64359_2281_1_106 (ec64359_2281_1_309 q p) ec64359_2281_1_55 (ec64359_2281_1_258 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_2281_1_311 q p ec64359_2281_1_55 (ec64359_2281_1_94 q p) (ec64359_2281_1_258 q p) (ec64359_2281_1_360 q p)

private theorem ec64359_2281_1_365 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 29936) ec64359_2281_1_111 (ec64359_2281_1_308 q p) ec64359_2281_1_47 (ec64359_2281_1_209 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_2281_1_317 q p ec64359_2281_1_47 ec64359_2281_1_90 (ec64359_2281_1_209 q p) (ec64359_2281_1_363 q p)

private theorem ec64359_2281_1_366 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29936) ec64359_2281_1_111 (ec64359_2281_1_308 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec64359_2281_1_90) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec64359_2281_1_111 ec64359_2281_1_47) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_2281_1_319 q p ec64359_2281_1_47 ec64359_2281_1_90 (ec64359_2281_1_209 q p) (ec64359_2281_1_363 q p)

private theorem ec64359_2281_1_367 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29936) ec64359_2281_1_111 (ec64359_2281_1_308 q p)) ec64359_2281_1_90 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec64359_2281_1_111 ec64359_2281_1_47) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_2281_1_314 q p ec64359_2281_1_47 ec64359_2281_1_90 (ec64359_2281_1_209 q p) (ec64359_2281_1_363 q p)

private theorem ec64359_2281_1_368 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 50640) ec64359_2281_1_106 (ec64359_2281_1_309 q p) ec64359_2281_1_49 (ec64359_2281_1_242 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_2281_1_311 q p ec64359_2281_1_49 ec64359_2281_1_19 (ec64359_2281_1_242 q p) (ec64359_2281_1_364 q p)

private theorem ec64359_2281_1_369 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 29936) ec64359_2281_1_111 (ec64359_2281_1_308 q p) ec64359_2281_1_38 (ec64359_2281_1_199 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_2281_1_317 q p ec64359_2281_1_38 ec64359_2281_1_19 (ec64359_2281_1_199 q p) (ec64359_2281_1_365 q p)

private theorem ec64359_2281_1_370 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 50640) ec64359_2281_1_106 (ec64359_2281_1_309 q p) ec64359_2281_1_39 (ec64359_2281_1_197 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_2281_1_311 q p ec64359_2281_1_39 (ec64359_2281_1_107 q p) (ec64359_2281_1_197 q p) (ec64359_2281_1_368 q p)

private theorem ec64359_2281_1_371 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 29936) ec64359_2281_1_111 (ec64359_2281_1_308 q p) ec64359_2281_1_27 (ec64359_2281_1_159 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_2281_1_317 q p ec64359_2281_1_27 ec64359_2281_1_16 (ec64359_2281_1_159 q p) (ec64359_2281_1_369 q p)

private theorem ec64359_2281_1_372 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 50640) ec64359_2281_1_106 (ec64359_2281_1_309 q p) ec64359_2281_1_29 (ec64359_2281_1_160 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_2281_1_311 q p ec64359_2281_1_29 ec64359_2281_1_16 (ec64359_2281_1_160 q p) (ec64359_2281_1_370 q p)

private theorem ec64359_2281_1_373 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 29936) ec64359_2281_1_111 (ec64359_2281_1_308 q p) ec64359_2281_1_2 (ec64359_2281_1_117 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_2281_1_317 q p ec64359_2281_1_2 ec64359_2281_1_31 (ec64359_2281_1_117 q p) (ec64359_2281_1_371 q p)

private theorem ec64359_2281_1_374 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 50640) ec64359_2281_1_106 (ec64359_2281_1_309 q p) ec64359_2281_1_1 (ec64359_2281_1_121 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_2281_1_311 q p ec64359_2281_1_1 ec64359_2281_1_31 (ec64359_2281_1_121 q p) (ec64359_2281_1_372 q p)

private theorem ec64359_2281_1_375 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_2281_1_315 q p) (Nat.mul (Nat.succ (nat_lit 319)) ec64359_2281_1_236) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_2281_1_332 q p ec64359_2281_1_236 Bool.false (nat_lit 319) (ec64359_2281_1_331 q p ec64359_2281_1_34 ec64359_2281_1_19 ec64359_2281_1_177 ec64359_2281_1_147 (ec64359_2281_1_325 q p ec64359_2281_1_15 ec64359_2281_1_171 (nat_lit 4) (ec64359_2281_1_310 q p ec64359_2281_1_70 ec64359_2281_1_15 (ec64359_2281_1_277 q p) (ec64359_2281_1_355 q p))) (ec64359_2281_1_313 q p ec64359_2281_1_49 ec64359_2281_1_19 (ec64359_2281_1_242 q p) (ec64359_2281_1_364 q p)) ec64359_2281_1_42)

private theorem ec64359_2281_1_376 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_2281_1_315 q p) ec64359_2281_1_261 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_2281_1_315 q p) (Nat.add ec64359_2281_1_247 ec64359_2281_1_261) (Bool.or Bool.false Bool.true) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_2281_1_320 q p ec64359_2281_1_247 ec64359_2281_1_261 Bool.false Bool.true (ec64359_2281_1_332 q p ec64359_2281_1_244 Bool.false (nat_lit 4) (ec64359_2281_1_333 q p ec64359_2281_1_103 ec64359_2281_1_32 ec64359_2281_1_174 ec64359_2281_1_182 (ec64359_2281_1_325 q p ec64359_2281_1_90 ec64359_2281_1_162 (nat_lit 594) (ec64359_2281_1_361 q p)) (ec64359_2281_1_321 q p ec64359_2281_1_15 ec64359_2281_1_176 (nat_lit 256) (ec64359_2281_1_313 q p ec64359_2281_1_70 ec64359_2281_1_15 (ec64359_2281_1_277 q p) (ec64359_2281_1_355 q p))) ec64359_2281_1_61))

private theorem ec64359_2281_1_377 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real ec64359_2281_1_19 ec64359_2281_1_34 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_2281_1_318 q p) (Nat.add ec64359_2281_1_173 ec64359_2281_1_137) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_2281_1_327 q p ec64359_2281_1_34 ec64359_2281_1_19 ec64359_2281_1_173 ec64359_2281_1_137 (ec64359_2281_1_330 q p ec64359_2281_1_15 ec64359_2281_1_161 (nat_lit 4) (ec64359_2281_1_319 q p ec64359_2281_1_62 ec64359_2281_1_15 (ec64359_2281_1_269 q p) (ec64359_2281_1_357 q p))) (ec64359_2281_1_314 q p ec64359_2281_1_38 ec64359_2281_1_19 (ec64359_2281_1_199 q p) (ec64359_2281_1_365 q p))

private theorem ec64359_2281_1_378 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_2281_1_318 q p) (Nat.add ec64359_2281_1_173 ec64359_2281_1_137) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_2281_1_377 q p ec64359_2281_1_42

private theorem ec64359_2281_1_379 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LE.le Real Real.instLE ec64359_2281_1_103 ec64359_2281_1_32 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_2281_1_318 q p) (Nat.add ec64359_2281_1_152 ec64359_2281_1_170) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_2281_1_329 q p ec64359_2281_1_103 ec64359_2281_1_32 ec64359_2281_1_152 ec64359_2281_1_170 (ec64359_2281_1_330 q p ec64359_2281_1_90 ec64359_2281_1_149 (nat_lit 594) (ec64359_2281_1_366 q p)) (ec64359_2281_1_328 q p ec64359_2281_1_15 ec64359_2281_1_164 (nat_lit 256) (ec64359_2281_1_314 q p ec64359_2281_1_62 ec64359_2281_1_15 (ec64359_2281_1_269 q p) (ec64359_2281_1_357 q p)))

private theorem ec64359_2281_1_380 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_2281_1_318 q p) (Nat.add ec64359_2281_1_152 ec64359_2281_1_170) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_2281_1_379 q p ec64359_2281_1_61

private theorem ec64359_2281_1_381 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real ec64359_2281_1_16 ec64359_2281_1_90 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_2281_1_315 q p) (Nat.add ec64359_2281_1_162 ec64359_2281_1_130) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_2281_1_331 q p ec64359_2281_1_90 ec64359_2281_1_16 ec64359_2281_1_162 ec64359_2281_1_130 (ec64359_2281_1_361 q p) (ec64359_2281_1_313 q p ec64359_2281_1_29 ec64359_2281_1_16 (ec64359_2281_1_160 q p) (ec64359_2281_1_370 q p))

private theorem ec64359_2281_1_382 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_2281_1_315 q p) (Nat.add ec64359_2281_1_162 ec64359_2281_1_130) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_2281_1_381 q p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.true)

private theorem ec64359_2281_1_383 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_2281_1_315 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec64359_2281_1_107 q p) ec64359_2281_1_105) (Nat.add ec64359_2281_1_141 ec64359_2281_1_172) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec64359_2281_1_315 q p) (ec64359_2281_1_107 q p) ec64359_2281_1_105 ec64359_2281_1_141 ec64359_2281_1_172 (ec64359_2281_1_313 q p ec64359_2281_1_39 (ec64359_2281_1_107 q p) (ec64359_2281_1_197 q p) (ec64359_2281_1_368 q p)) (ec64359_2281_1_321 q p ec64359_2281_1_90 ec64359_2281_1_163 (nat_lit 2) (ec64359_2281_1_362 q p))

private theorem ec64359_2281_1_384 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_2281_1_318 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec64359_2281_1_110 q p) ec64359_2281_1_105) (Nat.add ec64359_2281_1_153 ec64359_2281_1_156) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec64359_2281_1_318 q p) (ec64359_2281_1_110 q p) ec64359_2281_1_105 ec64359_2281_1_153 ec64359_2281_1_156 (ec64359_2281_1_314 q p ec64359_2281_1_51 (ec64359_2281_1_110 q p) (ec64359_2281_1_255 q p) (ec64359_2281_1_359 q p)) (ec64359_2281_1_328 q p ec64359_2281_1_90 ec64359_2281_1_148 (nat_lit 2) (ec64359_2281_1_367 q p))

private theorem ec64359_2281_1_385 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real (ec64359_2281_1_92 q p) (ec64359_2281_1_40 q p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_2281_1_318 q p) (Nat.add ec64359_2281_1_118 ec64359_2281_1_187) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_2281_1_324 q p (ec64359_2281_1_92 q p) (ec64359_2281_1_40 q p) ec64359_2281_1_118 ec64359_2281_1_187 (ec64359_2281_1_319 q p (nat_lit 1) (ec64359_2281_1_92 q p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 29936)) (ec64359_2281_1_373 q p)) (ec64359_2281_1_328 q p (ec64359_2281_1_22 q p) ec64359_2281_1_181 (nat_lit 3) (ec64359_2281_1_353 q p))

private theorem ec64359_2281_1_386 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real (ec64359_2281_1_107 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec64359_2281_1_94 q p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_2281_1_315 q p) (Nat.add ec64359_2281_1_140 ec64359_2281_1_154) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_2281_1_326 q p (ec64359_2281_1_107 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec64359_2281_1_94 q p)) ec64359_2281_1_140 ec64359_2281_1_154 (ec64359_2281_1_310 q p ec64359_2281_1_39 (ec64359_2281_1_107 q p) (ec64359_2281_1_197 q p) (ec64359_2281_1_368 q p)) (ec64359_2281_1_310 q p ec64359_2281_1_55 (ec64359_2281_1_94 q p) (ec64359_2281_1_258 q p) (ec64359_2281_1_360 q p))

private theorem ec64359_2281_1_387 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_2281_1_318 q p) (Nat.add ec64359_2281_1_118 ec64359_2281_1_187) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_2281_1_385 q p (ec64359_2281_1_67 q p)

private theorem ec64359_2281_1_388 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_2281_1_315 q p) (Nat.add ec64359_2281_1_140 ec64359_2281_1_154) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_2281_1_386 q p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.inv_rules Bool.true (ec64359_2281_1_85 q p)).1

private theorem ec64359_2281_1_389 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real (ec64359_2281_1_92 q p) (ec64359_2281_1_40 q p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_2281_1_315 q p) (Nat.add ec64359_2281_1_120 ec64359_2281_1_189) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_2281_1_326 q p (ec64359_2281_1_92 q p) (ec64359_2281_1_40 q p) ec64359_2281_1_120 ec64359_2281_1_189 (ec64359_2281_1_310 q p (nat_lit 1) (ec64359_2281_1_92 q p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 50640)) (ec64359_2281_1_374 q p)) (ec64359_2281_1_321 q p (ec64359_2281_1_22 q p) ec64359_2281_1_180 (nat_lit 3) (ec64359_2281_1_354 q p))

private theorem ec64359_2281_1_390 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_2281_1_315 q p) (Nat.add ec64359_2281_1_120 ec64359_2281_1_189) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_2281_1_389 q p (ec64359_2281_1_67 q p)

private theorem ec64359_2281_1_391 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_2281_1_318 q p) (Nat.mul (Nat.succ (nat_lit 191)) ec64359_2281_1_227) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_2281_1_322 q p ec64359_2281_1_227 Bool.false (nat_lit 191) (ec64359_2281_1_378 q p)

private theorem ec64359_2281_1_392 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real ec64359_2281_1_90 ec64359_2281_1_31 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_2281_1_315 q p) (Nat.add ec64359_2281_1_122 ec64359_2281_1_163) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_2281_1_331 q p ec64359_2281_1_31 ec64359_2281_1_90 ec64359_2281_1_122 ec64359_2281_1_163 (ec64359_2281_1_310 q p ec64359_2281_1_1 ec64359_2281_1_31 (ec64359_2281_1_121 q p) (ec64359_2281_1_372 q p)) (ec64359_2281_1_362 q p)

private theorem ec64359_2281_1_393 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_2281_1_318 q p) (Nat.mul (Nat.succ (nat_lit 2)) ec64359_2281_1_235) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_2281_1_322 q p ec64359_2281_1_235 Bool.false (nat_lit 2) (ec64359_2281_1_380 q p)

private theorem ec64359_2281_1_394 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_2281_1_315 q p) (Nat.add ec64359_2281_1_122 ec64359_2281_1_163) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_2281_1_392 q p ec64359_2281_1_136

private theorem ec64359_2281_1_395 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_2281_1_315 q p) (Nat.mul (Nat.succ (nat_lit 1279)) ec64359_2281_1_221) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_2281_1_332 q p ec64359_2281_1_221 Bool.false (nat_lit 1279) (ec64359_2281_1_382 q p)

private theorem ec64359_2281_1_396 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_2281_1_318 q p) (Nat.mul (Nat.succ (nat_lit 15)) ec64359_2281_1_223) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_2281_1_322 q p ec64359_2281_1_223 Bool.false (nat_lit 15) (ec64359_2281_1_387 q p)

private theorem ec64359_2281_1_397 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_2281_1_315 q p) (Nat.mul (Nat.succ (nat_lit 63)) ec64359_2281_1_220) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_2281_1_332 q p ec64359_2281_1_220 Bool.false (nat_lit 63) (ec64359_2281_1_388 q p)

private theorem ec64359_2281_1_398 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_2281_1_315 q p) (Nat.mul (Nat.succ (nat_lit 63)) ec64359_2281_1_224) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_2281_1_332 q p ec64359_2281_1_224 Bool.false (nat_lit 63) (ec64359_2281_1_390 q p)

private theorem ec64359_2281_1_399 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_2281_1_315 q p) (Nat.mul (Nat.succ (nat_lit 4121)) ec64359_2281_1_215) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_2281_1_332 q p ec64359_2281_1_215 Bool.false (nat_lit 4121) (ec64359_2281_1_394 q p)

private theorem ec64359_2281_1_400 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real ec64359_2281_1_16 ec64359_2281_1_90 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_2281_1_318 q p) (Nat.add ec64359_2281_1_149 ec64359_2281_1_132) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_2281_1_327 q p ec64359_2281_1_90 ec64359_2281_1_16 ec64359_2281_1_149 ec64359_2281_1_132 (ec64359_2281_1_366 q p) (ec64359_2281_1_314 q p ec64359_2281_1_27 ec64359_2281_1_16 (ec64359_2281_1_159 q p) (ec64359_2281_1_369 q p))

private theorem ec64359_2281_1_401 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_2281_1_318 q p) (Nat.add ec64359_2281_1_149 ec64359_2281_1_132) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_2281_1_400 q p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.true)

private theorem ec64359_2281_1_402 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_2281_1_318 q p) ec64359_2281_1_251 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_2281_1_318 q p) (Nat.add ec64359_2281_1_233 ec64359_2281_1_251) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_2281_1_323 q p ec64359_2281_1_233 ec64359_2281_1_251 Bool.false Bool.false (ec64359_2281_1_391 q p)

private theorem ec64359_2281_1_403 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_2281_1_318 q p) ec64359_2281_1_260 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_2281_1_318 q p) (Nat.add ec64359_2281_1_239 ec64359_2281_1_260) (Bool.or Bool.false Bool.true) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_2281_1_323 q p ec64359_2281_1_239 ec64359_2281_1_260 Bool.false Bool.true (ec64359_2281_1_393 q p)

private theorem ec64359_2281_1_404 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_2281_1_315 q p) ec64359_2281_1_240 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_2281_1_315 q p) (Nat.add ec64359_2281_1_226 ec64359_2281_1_240) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_2281_1_320 q p ec64359_2281_1_226 ec64359_2281_1_240 Bool.false Bool.false (ec64359_2281_1_395 q p)

private theorem ec64359_2281_1_405 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_2281_1_315 q p) ec64359_2281_1_229 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_2281_1_315 q p) (Nat.add ec64359_2281_1_225 ec64359_2281_1_229) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_2281_1_320 q p ec64359_2281_1_225 ec64359_2281_1_229 Bool.false Bool.false (ec64359_2281_1_397 q p)

private theorem ec64359_2281_1_406 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real ec64359_2281_1_90 ec64359_2281_1_31 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_2281_1_318 q p) (Nat.add ec64359_2281_1_126 ec64359_2281_1_148) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_2281_1_327 q p ec64359_2281_1_31 ec64359_2281_1_90 ec64359_2281_1_126 ec64359_2281_1_148 (ec64359_2281_1_319 q p ec64359_2281_1_2 ec64359_2281_1_31 (ec64359_2281_1_117 q p) (ec64359_2281_1_371 q p)) (ec64359_2281_1_367 q p)

private theorem ec64359_2281_1_407 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_2281_1_318 q p) (Nat.add ec64359_2281_1_126 ec64359_2281_1_148) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_2281_1_406 q p ec64359_2281_1_136

private theorem ec64359_2281_1_408 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_2281_1_318 q p) (Nat.mul (Nat.succ (nat_lit 767)) ec64359_2281_1_213) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_2281_1_322 q p ec64359_2281_1_213 Bool.false (nat_lit 767) (ec64359_2281_1_401 q p)

private theorem ec64359_2281_1_409 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_2281_1_315 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec64359_2281_1_35 ec64359_2281_1_19)) (Nat.add ec64359_2281_1_139 ec64359_2281_1_146) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec64359_2281_1_315 q p) ec64359_2281_1_35 ec64359_2281_1_19 ec64359_2281_1_139 ec64359_2281_1_146 (ec64359_2281_1_325 q p ec64359_2281_1_16 ec64359_2281_1_131 (nat_lit 4) (ec64359_2281_1_310 q p ec64359_2281_1_29 ec64359_2281_1_16 (ec64359_2281_1_160 q p) (ec64359_2281_1_370 q p))) (ec64359_2281_1_310 q p ec64359_2281_1_49 ec64359_2281_1_19 (ec64359_2281_1_242 q p) (ec64359_2281_1_364 q p))

private theorem ec64359_2281_1_410 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29936) ec64359_2281_1_111 (ec64359_2281_1_308 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec64359_2281_1_108 q p)) (ec64359_2281_1_112 ec64359_2281_1_101) → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 29936) ec64359_2281_1_111 (Nat.add (Nat.add ec64359_2281_1_335 ec64359_2281_1_337) (Nat.mul (Nat.succ n) (Nat.add (ec64359_2281_1_112 ec64359_2281_1_101) (Nat.add ec64359_2281_1_153 ec64359_2281_1_156))))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29936) ec64359_2281_1_111 (ec64359_2281_1_308 q p)) (Nat.add ec64359_2281_1_335 ec64359_2281_1_337) Bool.true → @LT.lt Real Real.instLT (ec64359_2281_1_200 q p) (ec64359_2281_1_108 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 29936) ec64359_2281_1_111 (ec64359_2281_1_308 q p) (Nat.add ec64359_2281_1_335 ec64359_2281_1_337) (ec64359_2281_1_200 q p) (ec64359_2281_1_108 q p) (Nat.add ec64359_2281_1_153 ec64359_2281_1_156) (ec64359_2281_1_112 ec64359_2281_1_101) (ec64359_2281_1_384 q p)

private theorem ec64359_2281_1_411 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LE.le Real Real.instLE (ec64359_2281_1_108 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec64359_2281_1_107 q p) ec64359_2281_1_105) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_2281_1_315 q p) (Nat.add ec64359_2281_1_201 ec64359_2281_1_228) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_2281_1_333 q p (ec64359_2281_1_108 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec64359_2281_1_107 q p) ec64359_2281_1_105) ec64359_2281_1_201 ec64359_2281_1_228 (ec64359_2281_1_310 q p ec64359_2281_1_99 (ec64359_2281_1_108 q p) (ec64359_2281_1_304 q p) (ec64359_2281_1_316 q p)) (ec64359_2281_1_383 q p)

private theorem ec64359_2281_1_412 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_2281_1_318 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec64359_2281_1_35 ec64359_2281_1_19)) (Nat.add ec64359_2281_1_142 ec64359_2281_1_138) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec64359_2281_1_318 q p) ec64359_2281_1_35 ec64359_2281_1_19 ec64359_2281_1_142 ec64359_2281_1_138 (ec64359_2281_1_330 q p ec64359_2281_1_16 ec64359_2281_1_134 (nat_lit 4) (ec64359_2281_1_319 q p ec64359_2281_1_27 ec64359_2281_1_16 (ec64359_2281_1_159 q p) (ec64359_2281_1_369 q p))) (ec64359_2281_1_319 q p ec64359_2281_1_38 ec64359_2281_1_19 (ec64359_2281_1_199 q p) (ec64359_2281_1_365 q p))

private theorem ec64359_2281_1_413 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_2281_1_318 q p) (Nat.mul (Nat.succ (nat_lit 2517)) ec64359_2281_1_210) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_2281_1_322 q p ec64359_2281_1_210 Bool.false (nat_lit 2517) (ec64359_2281_1_407 q p)

private theorem ec64359_2281_1_414 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_2281_1_315 q p) ec64359_2281_1_18 ec64359_2281_1_192 → @Eq Real ec64359_2281_1_18 ec64359_2281_1_53 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_2281_1_315 q p) (Nat.add ec64359_2281_1_216 ec64359_2281_1_192) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_2281_1_331 q p ec64359_2281_1_53 ec64359_2281_1_18 ec64359_2281_1_216 ec64359_2281_1_192 (ec64359_2281_1_409 q p)

private theorem ec64359_2281_1_415 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_2281_1_318 q p) ec64359_2281_1_278 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_2281_1_318 q p) (Nat.add ec64359_2281_1_218 ec64359_2281_1_278) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_2281_1_323 q p ec64359_2281_1_218 ec64359_2281_1_278 Bool.false Bool.false (ec64359_2281_1_408 q p)

private theorem ec64359_2281_1_416 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_2281_1_318 q p) ec64359_2281_1_18 ec64359_2281_1_195 → @Eq Real ec64359_2281_1_18 ec64359_2281_1_53 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_2281_1_318 q p) (Nat.add ec64359_2281_1_212 ec64359_2281_1_195) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_2281_1_327 q p ec64359_2281_1_53 ec64359_2281_1_18 ec64359_2281_1_212 ec64359_2281_1_195 (ec64359_2281_1_412 q p)

private theorem ec64359_2281_1_417 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 29936) ec64359_2281_1_111 (Nat.add (Nat.add ec64359_2281_1_335 ec64359_2281_1_337) (Nat.mul (Nat.succ n) (Nat.add (ec64359_2281_1_112 ec64359_2281_1_101) (Nat.add ec64359_2281_1_153 ec64359_2281_1_156))))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29936) ec64359_2281_1_111 (ec64359_2281_1_308 q p)) (Nat.add ec64359_2281_1_335 ec64359_2281_1_337) Bool.true → @LT.lt Real Real.instLT (ec64359_2281_1_200 q p) (ec64359_2281_1_108 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_2281_1_410 q p (ec64359_2281_1_319 q p ec64359_2281_1_101 (ec64359_2281_1_108 q p) (ec64359_2281_1_305 q p) (ec64359_2281_1_312 q p))

private theorem ec64359_2281_1_418 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 29936) ec64359_2281_1_111 (Nat.add (Nat.add ec64359_2281_1_335 ec64359_2281_1_337) (Nat.mul (Nat.succ (nat_lit 15)) (Nat.add (ec64359_2281_1_112 ec64359_2281_1_101) (Nat.add ec64359_2281_1_153 ec64359_2281_1_156))))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29936) ec64359_2281_1_111 (ec64359_2281_1_308 q p)) (Nat.add ec64359_2281_1_335 ec64359_2281_1_337) Bool.true → @LT.lt Real Real.instLT (ec64359_2281_1_200 q p) (ec64359_2281_1_108 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_2281_1_417 q p (nat_lit 15)

private theorem ec64359_2281_1_419 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29936) ec64359_2281_1_111 (ec64359_2281_1_308 q p)) (Nat.add ec64359_2281_1_335 ec64359_2281_1_337) Bool.true → @LT.lt Real Real.instLT (ec64359_2281_1_200 q p) (ec64359_2281_1_108 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_2281_1_418 q p (@Eq.refl Bool Bool.true)

private theorem ec64359_2281_1_420 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real ec64359_2281_1_18 ec64359_2281_1_53 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_2281_1_315 q p) (Nat.add ec64359_2281_1_216 ec64359_2281_1_192) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_2281_1_414 q p (ec64359_2281_1_313 q p ec64359_2281_1_91 ec64359_2281_1_18 (ec64359_2281_1_302 q p) (ec64359_2281_1_342 q p))

private theorem ec64359_2281_1_421 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_2281_1_315 q p) (Nat.add ec64359_2281_1_216 ec64359_2281_1_192) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_2281_1_420 q p ec64359_2281_1_59

private theorem ec64359_2281_1_422 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real ec64359_2281_1_18 ec64359_2281_1_53 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_2281_1_318 q p) (Nat.add ec64359_2281_1_212 ec64359_2281_1_195) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_2281_1_416 q p (ec64359_2281_1_314 q p ec64359_2281_1_89 ec64359_2281_1_18 (ec64359_2281_1_303 q p) (ec64359_2281_1_341 q p))

private theorem ec64359_2281_1_423 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_2281_1_318 q p) (Nat.add ec64359_2281_1_212 ec64359_2281_1_195) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_2281_1_422 q p ec64359_2281_1_59

private theorem ec64359_2281_1_424 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_2281_1_315 q p) (Nat.mul (Nat.succ (nat_lit 319)) ec64359_2281_1_264) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_2281_1_332 q p ec64359_2281_1_264 Bool.false (nat_lit 319) (ec64359_2281_1_421 q p)

private theorem ec64359_2281_1_425 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_2281_1_318 q p) (Nat.mul (Nat.succ (nat_lit 191)) ec64359_2281_1_262) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_2281_1_322 q p ec64359_2281_1_262 Bool.false (nat_lit 191) (ec64359_2281_1_423 q p)

private theorem ec64359_2281_1_426 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_2281_1_318 q p) (Nat.add ec64359_2281_1_233 ec64359_2281_1_251) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_2281_1_402 q p (ec64359_2281_1_322 q p ec64359_2281_1_249 Bool.false (nat_lit 191) (ec64359_2281_1_329 q p ec64359_2281_1_158 (ec64359_2281_1_22 q p) ec64359_2281_1_188 ec64359_2281_1_181 (ec64359_2281_1_319 q p ec64359_2281_1_78 ec64359_2281_1_158 (ec64359_2281_1_285 q p) (ec64359_2281_1_350 q p)) (ec64359_2281_1_353 q p) (ec64359_2281_1_346 q p)))

private theorem ec64359_2281_1_427 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_2281_1_315 q p) (Nat.add ec64359_2281_1_144 ec64359_2281_1_222) (Bool.or Bool.true Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_2281_1_320 q p ec64359_2281_1_144 ec64359_2281_1_222 Bool.true Bool.false (ec64359_2281_1_332 q p ec64359_2281_1_133 Bool.true (nat_lit 4121) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec64359_2281_1_315 q p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec64359_2281_1_31 (nat_lit 0) ec64359_2281_1_127 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec64359_2281_1_315 q p)) (ec64359_2281_1_313 q p ec64359_2281_1_1 ec64359_2281_1_31 (ec64359_2281_1_121 q p) (ec64359_2281_1_372 q p)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (ec64359_2281_1_399 q p)

private theorem ec64359_2281_1_428 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_2281_1_318 q p) (Nat.add ec64359_2281_1_145 ec64359_2281_1_214) (Bool.or Bool.true Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_2281_1_323 q p ec64359_2281_1_145 ec64359_2281_1_214 Bool.true Bool.false (ec64359_2281_1_322 q p ec64359_2281_1_129 Bool.true (nat_lit 2517) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec64359_2281_1_318 q p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec64359_2281_1_31 (nat_lit 0) ec64359_2281_1_125 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec64359_2281_1_318 q p)) (ec64359_2281_1_314 q p ec64359_2281_1_2 ec64359_2281_1_31 (ec64359_2281_1_117 q p) (ec64359_2281_1_371 q p)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (ec64359_2281_1_413 q p)

private theorem ec64359_2281_1_429 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_2281_1_315 q p) (Nat.add ec64359_2281_1_256 ec64359_2281_1_266) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_2281_1_320 q p ec64359_2281_1_256 ec64359_2281_1_266 Bool.false Bool.false (ec64359_2281_1_332 q p ec64359_2281_1_253 Bool.false (nat_lit 319) (ec64359_2281_1_331 q p ec64359_2281_1_18 ec64359_2281_1_158 ec64359_2281_1_193 ec64359_2281_1_183 (ec64359_2281_1_310 q p ec64359_2281_1_91 ec64359_2281_1_18 (ec64359_2281_1_302 q p) (ec64359_2281_1_342 q p)) (ec64359_2281_1_313 q p ec64359_2281_1_83 ec64359_2281_1_158 (ec64359_2281_1_286 q p) (ec64359_2281_1_349 q p)) ec64359_2281_1_219)) (ec64359_2281_1_424 q p)

private theorem ec64359_2281_1_430 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_2281_1_318 q p) (Nat.add ec64359_2281_1_241 ec64359_2281_1_230) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_2281_1_323 q p ec64359_2281_1_241 ec64359_2281_1_230 Bool.false Bool.false (ec64359_2281_1_322 q p ec64359_2281_1_234 Bool.false (nat_lit 15) (ec64359_2281_1_324 q p (ec64359_2281_1_110 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec64359_2281_1_95 q p)) ec64359_2281_1_157 ec64359_2281_1_168 (ec64359_2281_1_319 q p ec64359_2281_1_51 (ec64359_2281_1_110 q p) (ec64359_2281_1_255 q p) (ec64359_2281_1_359 q p)) (ec64359_2281_1_319 q p ec64359_2281_1_69 (ec64359_2281_1_95 q p) (ec64359_2281_1_272 q p) (ec64359_2281_1_356 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.inv_rules Bool.true (ec64359_2281_1_86 q p)).1)) (ec64359_2281_1_396 q p)

private theorem ec64359_2281_1_431 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_2281_1_318 q p) (Nat.add ec64359_2281_1_257 ec64359_2281_1_265) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_2281_1_323 q p ec64359_2281_1_257 ec64359_2281_1_265 Bool.false Bool.false (ec64359_2281_1_322 q p ec64359_2281_1_254 Bool.false (nat_lit 191) (ec64359_2281_1_327 q p ec64359_2281_1_18 ec64359_2281_1_158 ec64359_2281_1_194 ec64359_2281_1_185 (ec64359_2281_1_319 q p ec64359_2281_1_89 ec64359_2281_1_18 (ec64359_2281_1_303 q p) (ec64359_2281_1_341 q p)) (ec64359_2281_1_314 q p ec64359_2281_1_78 ec64359_2281_1_158 (ec64359_2281_1_285 q p) (ec64359_2281_1_350 q p)) ec64359_2281_1_219)) (ec64359_2281_1_425 q p)

private theorem ec64359_2281_1_432 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_2281_1_315 q p) (Nat.add ec64359_2281_1_226 ec64359_2281_1_240) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_2281_1_404 q p (ec64359_2281_1_375 q p)

private theorem ec64359_2281_1_433 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_2281_1_315 q p) ec64359_2281_1_289 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_2281_1_315 q p) (Nat.add ec64359_2281_1_274 ec64359_2281_1_289) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_2281_1_320 q p ec64359_2281_1_274 ec64359_2281_1_289 Bool.false Bool.false (ec64359_2281_1_432 q p)

private theorem ec64359_2281_1_434 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_2281_1_315 q p) (Nat.add ec64359_2281_1_225 ec64359_2281_1_229) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_2281_1_405 q p (ec64359_2281_1_398 q p)

private theorem ec64359_2281_1_435 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_2281_1_318 q p) (Nat.add ec64359_2281_1_250 ec64359_2281_1_287) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_2281_1_323 q p ec64359_2281_1_250 ec64359_2281_1_287 Bool.false Bool.false (ec64359_2281_1_322 q p ec64359_2281_1_246 Bool.false (nat_lit 15) (ec64359_2281_1_327 q p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 15) (ec64359_2281_1_22 q p)) (ec64359_2281_1_95 q p) ec64359_2281_1_184 ec64359_2281_1_169 (ec64359_2281_1_330 q p (ec64359_2281_1_22 q p) ec64359_2281_1_179 (nat_lit 15) (ec64359_2281_1_319 q p ec64359_2281_1_77 (ec64359_2281_1_22 q p) (ec64359_2281_1_282 q p) (ec64359_2281_1_352 q p))) (ec64359_2281_1_314 q p ec64359_2281_1_69 (ec64359_2281_1_95 q p) (ec64359_2281_1_272 q p) (ec64359_2281_1_356 q p)) (ec64359_2281_1_23 q p ec64359_2281_1_24 (@Eq.refl Bool Bool.true)).2.2.1)) (ec64359_2281_1_431 q p)

private theorem ec64359_2281_1_436 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_2281_1_315 q p) (Nat.add ec64359_2281_1_247 ec64359_2281_1_261) (Bool.or Bool.false Bool.true) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_2281_1_376 q p (ec64359_2281_1_427 q p)

private theorem ec64359_2281_1_437 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_2281_1_315 q p) (Nat.add ec64359_2281_1_245 ec64359_2281_1_288) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_2281_1_320 q p ec64359_2281_1_245 ec64359_2281_1_288 Bool.false Bool.false (ec64359_2281_1_332 q p ec64359_2281_1_243 Bool.false (nat_lit 63) (ec64359_2281_1_331 q p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 8) (ec64359_2281_1_22 q p)) (ec64359_2281_1_94 q p) ec64359_2281_1_190 ec64359_2281_1_155 (ec64359_2281_1_325 q p (ec64359_2281_1_22 q p) ec64359_2281_1_178 (nat_lit 8) (ec64359_2281_1_310 q p ec64359_2281_1_75 (ec64359_2281_1_22 q p) (ec64359_2281_1_281 q p) (ec64359_2281_1_351 q p))) (ec64359_2281_1_313 q p ec64359_2281_1_55 (ec64359_2281_1_94 q p) (ec64359_2281_1_258 q p) (ec64359_2281_1_360 q p)) (ec64359_2281_1_23 q p ec64359_2281_1_20 (@Eq.refl Bool Bool.true)).2.2.1)) (ec64359_2281_1_429 q p)

private theorem ec64359_2281_1_438 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_2281_1_315 q p) ec64359_2281_1_299 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_2281_1_315 q p) (Nat.add ec64359_2281_1_283 ec64359_2281_1_299) (Bool.or Bool.true Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_2281_1_320 q p ec64359_2281_1_283 ec64359_2281_1_299 Bool.true Bool.false (ec64359_2281_1_436 q p)

private theorem ec64359_2281_1_439 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_2281_1_318 q p) ec64359_2281_1_301 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_2281_1_318 q p) (Nat.add ec64359_2281_1_307 ec64359_2281_1_301) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_2281_1_323 q p ec64359_2281_1_307 ec64359_2281_1_301 Bool.false Bool.false (ec64359_2281_1_435 q p)

private theorem ec64359_2281_1_440 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_2281_1_318 q p) (Nat.add ec64359_2281_1_237 ec64359_2281_1_275) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_2281_1_323 q p ec64359_2281_1_237 ec64359_2281_1_275 Bool.false Bool.false (ec64359_2281_1_322 q p ec64359_2281_1_232 Bool.false (nat_lit 15) (ec64359_2281_1_327 q p (ec64359_2281_1_102 q p) (ec64359_2281_1_108 q p) ec64359_2281_1_119 ec64359_2281_1_198 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec64359_2281_1_318 q p) (ec64359_2281_1_92 q p) ec64359_2281_1_119 (ec64359_2281_1_314 q p (nat_lit 1) (ec64359_2281_1_92 q p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 29936)) (ec64359_2281_1_373 q p))) (ec64359_2281_1_314 q p ec64359_2281_1_101 (ec64359_2281_1_108 q p) (ec64359_2281_1_305 q p) (ec64359_2281_1_312 q p)) (ec64359_2281_1_96 q p))) (ec64359_2281_1_430 q p)

private theorem ec64359_2281_1_441 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_2281_1_315 q p) ec64359_2281_1_334 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_2281_1_315 q p) (Nat.add ec64359_2281_1_306 ec64359_2281_1_334) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_2281_1_320 q p ec64359_2281_1_306 ec64359_2281_1_334 Bool.false Bool.false (ec64359_2281_1_437 q p)

private theorem ec64359_2281_1_442 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_2281_1_318 q p) (Nat.add ec64359_2281_1_239 ec64359_2281_1_260) (Bool.or Bool.false Bool.true) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_2281_1_403 q p (ec64359_2281_1_428 q p)

private theorem ec64359_2281_1_443 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_2281_1_318 q p) (Nat.add ec64359_2281_1_218 ec64359_2281_1_278) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_2281_1_415 q p (ec64359_2281_1_426 q p)

private theorem ec64359_2281_1_444 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_2281_1_318 q p) ec64359_2281_1_300 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_2281_1_318 q p) (Nat.add ec64359_2281_1_280 ec64359_2281_1_300) (Bool.or Bool.true Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_2281_1_323 q p ec64359_2281_1_280 ec64359_2281_1_300 Bool.true Bool.false (ec64359_2281_1_442 q p)

private theorem ec64359_2281_1_445 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_2281_1_315 q p) (Nat.add ec64359_2281_1_238 ec64359_2281_1_273) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_2281_1_320 q p ec64359_2281_1_238 ec64359_2281_1_273 Bool.false Bool.false (ec64359_2281_1_332 q p ec64359_2281_1_231 Bool.false (nat_lit 63) (ec64359_2281_1_331 q p (ec64359_2281_1_102 q p) (ec64359_2281_1_108 q p) ec64359_2281_1_116 ec64359_2281_1_196 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec64359_2281_1_315 q p) (ec64359_2281_1_92 q p) ec64359_2281_1_116 (ec64359_2281_1_313 q p (nat_lit 1) (ec64359_2281_1_92 q p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 50640)) (ec64359_2281_1_374 q p))) (ec64359_2281_1_313 q p ec64359_2281_1_99 (ec64359_2281_1_108 q p) (ec64359_2281_1_304 q p) (ec64359_2281_1_316 q p)) (ec64359_2281_1_96 q p))) (ec64359_2281_1_434 q p)

private theorem ec64359_2281_1_446 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_2281_1_318 q p) (Nat.add ec64359_2281_1_307 ec64359_2281_1_301) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_2281_1_439 q p (ec64359_2281_1_443 q p)

private theorem ec64359_2281_1_447 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_2281_1_315 q p) (Nat.add ec64359_2281_1_283 ec64359_2281_1_299) (Bool.or Bool.true Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_2281_1_438 q p (ec64359_2281_1_445 q p)

private theorem ec64359_2281_1_448 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_2281_1_318 q p) (Nat.add ec64359_2281_1_280 ec64359_2281_1_300) (Bool.or Bool.true Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_2281_1_444 q p (ec64359_2281_1_440 q p)

private theorem ec64359_2281_1_449 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_2281_1_315 q p) ec64359_2281_1_339 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_2281_1_315 q p) (Nat.add ec64359_2281_1_336 ec64359_2281_1_339) (Bool.or Bool.true Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_2281_1_320 q p ec64359_2281_1_336 ec64359_2281_1_339 Bool.true Bool.false (ec64359_2281_1_447 q p)

private theorem ec64359_2281_1_450 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_2281_1_318 q p) ec64359_2281_1_337 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_2281_1_318 q p) (Nat.add ec64359_2281_1_335 ec64359_2281_1_337) (Bool.or Bool.true Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_2281_1_323 q p ec64359_2281_1_335 ec64359_2281_1_337 Bool.true Bool.false (ec64359_2281_1_448 q p)

private theorem ec64359_2281_1_451 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_2281_1_318 q p) (Nat.add ec64359_2281_1_335 ec64359_2281_1_337) (Bool.or Bool.true Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_2281_1_450 q p (ec64359_2281_1_446 q p)

private theorem ec64359_2281_1_452 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LT.lt Real Real.instLT (ec64359_2281_1_200 q p) (ec64359_2281_1_108 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_2281_1_419 q p (ec64359_2281_1_451 q p)

private theorem ec64359_2281_1_453 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec64359_2281_1_98 q p) (ec64359_2281_1_109 q p) → False :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec64359_2281_1_98 q p) (ec64359_2281_1_109 q p)) (ec64359_2281_1_108 q p) (ec64359_2281_1_200 q p) (ec64359_2281_1_124 q p (ec64359_2281_1_104 q p) (ec64359_2281_1_347 q p)) (ec64359_2281_1_452 q p)

private theorem ec64359_2281_1_454 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LT.lt Real Real.instLT (ec64359_2281_1_109 q p) (ec64359_2281_1_98 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec64359_2281_1_98 q p) (ec64359_2281_1_109 q p) (ec64359_2281_1_453 q p)

private theorem ec64359_2281_1_455 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_2281_1_293 q p) (Nat.add ec64359_2281_1_100 ec64359_2281_1_76) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_2281_1_295 q p (ec64359_2281_1_109 q p) (ec64359_2281_1_98 q p) ec64359_2281_1_100 ec64359_2281_1_76 (ec64359_2281_1_298 q p (ec64359_2281_1_104 q p) ec64359_2281_1_87 (nat_lit 4) (ec64359_2281_1_291 q p ec64359_2281_1_45 (ec64359_2281_1_104 q p) (ec64359_2281_1_279 q p) (ec64359_2281_1_290 q p))) (ec64359_2281_1_343 q p) (ec64359_2281_1_454 q p)

private theorem ec64359_2281_1_456 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_2281_1_293 q p) (Nat.add ec64359_2281_1_208 ec64359_2281_1_166) (Bool.or Bool.false Bool.true) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_2281_1_296 q p ec64359_2281_1_208 ec64359_2281_1_166 Bool.false Bool.true (ec64359_2281_1_297 q p ec64359_2281_1_203 Bool.false (nat_lit 3) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec64359_2281_1_293 q p) (ec64359_2281_1_211 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec64359_2281_1_97 q p) (ec64359_2281_1_104 q p)) ec64359_2281_1_68 ec64359_2281_1_175 (ec64359_2281_1_291 q p ec64359_2281_1_6 (ec64359_2281_1_211 q p) (ec64359_2281_1_191 q p) (ec64359_2281_1_344 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec64359_2281_1_293 q p) (ec64359_2281_1_97 q p) (ec64359_2281_1_104 q p) ec64359_2281_1_82 ec64359_2281_1_88 (ec64359_2281_1_294 q p ec64359_2281_1_36 (ec64359_2281_1_97 q p) (ec64359_2281_1_271 q p) (ec64359_2281_1_338 q p)) (ec64359_2281_1_294 q p ec64359_2281_1_45 (ec64359_2281_1_104 q p) (ec64359_2281_1_279 q p) (ec64359_2281_1_290 q p))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.add_rule (ec64359_2281_1_97 q p) (ec64359_2281_1_104 q p)))) (ec64359_2281_1_455 q p)

private theorem ec64359_2281_1_457 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_2281_1_315 q p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_2281_1_315 q p) (Nat.mul (Nat.succ n) k) s :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_2281_1_332 q p

private theorem ec64359_2281_1_459 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_2281_1_293 q p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_2281_1_293 q p) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_2281_1_293 q p) (Nat.add k l) (Bool.or s t) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_2281_1_296 q p

private theorem ec64359_2281_1_463 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 72) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 72) ec64359_2281_1_50 (ec64359_2281_1_284 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 72) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 72) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 72) ec64359_2281_1_50 (ec64359_2281_1_284 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec64359_2281_1_50 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_2281_1_291 q p

private theorem ec64359_2281_1_465 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_2281_1_293 q p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_2281_1_293 q p) (Nat.mul (Nat.succ n) k) s :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_2281_1_297 q p

private theorem ec64359_2281_1_466 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 72) ec64359_2281_1_50 (ec64359_2281_1_284 q p) ec64359_2281_1_6 (ec64359_2281_1_191 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_2281_1_348 q p

private theorem ec64359_2281_1_467 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 72) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 72) ec64359_2281_1_50 (ec64359_2281_1_284 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 72) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 72) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 72) ec64359_2281_1_50 (ec64359_2281_1_284 q p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec64359_2281_1_50 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_2281_1_294 q p

private theorem ec64359_2281_1_468 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), Not (@LE.le Real (@Preorder.toLE Real Real.instPreorder) (ec64359_2281_1_211 q p) (ec64359_2281_1_165 q p)) → False :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Not (@LE.le Real (@Preorder.toLE Real Real.instPreorder) (ec64359_2281_1_211 q p) (ec64359_2281_1_165 q p))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 50640) ec64359_2281_1_106 (ec64359_2281_1_309 q p) (Nat.add ec64359_2281_1_336 ec64359_2281_1_339) (ec64359_2281_1_449 q p (ec64359_2281_1_441 q p (ec64359_2281_1_433 q p (ec64359_2281_1_320 q p ec64359_2281_1_252 ec64359_2281_1_268 Bool.false Bool.false (ec64359_2281_1_457 q p ec64359_2281_1_248 Bool.false (nat_lit 319) (ec64359_2281_1_333 q p ec64359_2281_1_158 (ec64359_2281_1_22 q p) ec64359_2281_1_186 ec64359_2281_1_180 (ec64359_2281_1_310 q p ec64359_2281_1_83 ec64359_2281_1_158 (ec64359_2281_1_286 q p) (ec64359_2281_1_349 q p)) (ec64359_2281_1_354 q p) (ec64359_2281_1_346 q p))) (ec64359_2281_1_457 q p ec64359_2281_1_267 Bool.false (nat_lit 63) (ec64359_2281_1_411 q p (ec64359_2281_1_124 q p (ec64359_2281_1_458 q p) (ec64359_2281_1_347 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 72) ec64359_2281_1_50 (ec64359_2281_1_284 q p) (Nat.add ec64359_2281_1_217 ec64359_2281_1_259) (ec64359_2281_1_462 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec64359_2281_1_458 q p)) ec64359_2281_1_76 (Nat.mul (nat_lit 4) ec64359_2281_1_79) (ec64359_2281_1_343 q p) (ec64359_2281_1_298 q p (ec64359_2281_1_458 q p) ec64359_2281_1_79 (nat_lit 4) (ec64359_2281_1_463 q p ec64359_2281_1_36 (ec64359_2281_1_458 q p) (ec64359_2281_1_271 q p) (ec64359_2281_1_338 q p))) (nat_lit 0) (@Eq.refl Bool Bool.true) Bool.true (ec64359_2281_1_459 q p ec64359_2281_1_217 ec64359_2281_1_259 Bool.true Bool.true (ec64359_2281_1_459 q p ec64359_2281_1_135 ec64359_2281_1_150 Bool.true Bool.false (ec64359_2281_1_465 q p ec64359_2281_1_123 Bool.true (nat_lit 3) (ec64359_2281_1_295 q p (ec64359_2281_1_464 q p) (ec64359_2281_1_461 q p) ec64359_2281_1_63 ec64359_2281_1_71 (ec64359_2281_1_463 q p (nat_lit 1) (ec64359_2281_1_464 q p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 72)) (ec64359_2281_1_466 q p)) (ec64359_2281_1_467 q p ec64359_2281_1_6 (ec64359_2281_1_461 q p) (ec64359_2281_1_191 q p) (ec64359_2281_1_344 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe (ec64359_2281_1_461 q p) (ec64359_2281_1_165 q p) h))) (ec64359_2281_1_465 q p ec64359_2281_1_143 Bool.false (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec64359_2281_1_460 q p) (ec64359_2281_1_462 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec64359_2281_1_464 q p)) ec64359_2281_1_74 ec64359_2281_1_73 (ec64359_2281_1_463 q p ec64359_2281_1_21 (ec64359_2281_1_462 q p) (ec64359_2281_1_263 q p) (ec64359_2281_1_340 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec64359_2281_1_460 q p) (ec64359_2281_1_464 q p) ec64359_2281_1_65 (nat_lit 2) (ec64359_2281_1_467 q p (nat_lit 1) (ec64359_2281_1_464 q p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 72)) (ec64359_2281_1_466 q p))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec64359_2281_1_464 q p) (ec64359_2281_1_462 q p) Bool.false (nat_lit 1) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.right (ec64359_2281_1_462 q p) ec64359_2281_1_52 Bool.false (nat_lit 1) (nat_lit 2) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.inv ec64359_2281_1_43 Bool.false (nat_lit 2) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 2)))))))) (ec64359_2281_1_456 q p)))))))))) (@Eq.refl Bool Bool.true)

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
theorem strip_of_pin (hP : P ∈ l.zone i)
    (h : |Q 0 / j - P 0 / i| ≤ (p.B ^ 8)⁻¹) : Q ∈ l.strip j := by
  apply le_trans (abs_sub_le _ (P 0 / i) _)
  exact le_trans (add_le_add h hP.1.le) (by 
                                              exact (@Classical.byContradiction (@LE.le Real (@Preorder.toLE Real Real.instPreorder) (ec64359_2281_1_211 q p) (ec64359_2281_1_165 q p)) (ec64359_2281_1_468 q p)))

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Resonance_Tangent_Multiply
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.rigid_neBot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instIsFiniteMeasurePlaneAngular _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Tent.mask_headProfile _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.coe_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.coe_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.hull_singleton _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_seg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_at_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_seg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.zero_mem _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Graded.degreeView_rel _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Low.dest_comap _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.profile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.scale_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.shift_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.sideProfile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.coord_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_coord _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_s _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.zero_coord _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_of _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finInf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finSup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.dual_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.finset_inf'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.inf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.sup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.fold_page1 _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.fold_page2 _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.norm_tip _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_one _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_reflY _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_symm _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psiPL_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Propagate.Window.trims_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.mem_retained _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_read _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_withLows _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.axis_inner _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.inner_axis _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.scaleSites_one _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.fee_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_eq_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The filtered multiplication identity

For a fixed pair of input bins the product of the representatives is
congruent to the sum of representatives over retained packets (the heart
of Lemma t:transfer).

We include even the pairs with an unaccepted input bin. The localization
argument handles all pairs uniformly; a pair of possible shallow points
automatically qualifies for acceptance, and moreover retention of an
output bin at their sum, by the zone fraction geometry.

This gives localization to a region where we can patch in an argument
using the exact genuine-vector identity. There we reason by high depth
rather than just affine depth plus precision. In particular we take
advantage of the wider strips for remainders.
-/

section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent
open OAI.NumberTheory.Transcendence.Tensor (Plane)

open Probes (Depth)

variable {q : ℕ} {p : Params q} {l : Tangent p p.psi} {E : Type} {D : Depth q E}
  {n : ℕ}

open Params (Bin)

variable {i : ℕ} {b c w : p.Bin} {P Q : Plane}

private theorem pin (hi : 1 ≤ i) (hik : i + 1 ≤ p.k)
    (h : P + Q ∈ l.routed i b c) (hp : P ∉ off b) (hq : Q ∉ off c) :
    P ∈ l.strip 1 ∧ Q ∈ l.strip i := by
  have near {u : p.Bin} {X : Plane} (hx : X ∉ off u) :
      X ∈ u.sector ∨ p.W * ‖X‖ ≤ p.B ^ 4 :=
    or_iff_not_imp_left.mpr fun hn => le_of_not_ge fun h' => hx ⟨hn, h'⟩
  rcases h with ⟨hz, w, hr, hs⟩
  have hi' := Nat.succ_pos i
  obtain ⟨hP, hQ⟩ := hr.pin_of_near_q846 hi (near hp) (near hq) rfl
    (zone_pos_q846 hi' hz) (zone_upper_q846 hi' hik hz) hs
  exact ⟨strip_of_pin hz (by simpa using hP), strip_of_pin hz hQ⟩

variable {x y : Sig n E (ZMod q)} {z : p.Bin → Sig n E (ZMod q)} {s : Finset p.Bin}

/-- On the routed region, the product of representatives agrees to high
depth with the genuine product. Here the split pieces need off-sector
depth globally (not just within the zone), so we can apply the pin. -/
private theorem product_high_q846_oai
    (hik : i + 1 ≤ p.k) (hx : Ready p D 1 x) (hy : Ready p D i y)
    (hb : High p (lift D x) (off b)) (hc : High p (lift D y) (off c)) :
    High p (lift D (x * y) - l.rep D 1 x * l.rep D i y) (l.routed i b c) := by
  rw [map_mul, show lift D x * lift D y - l.rep D 1 x * l.rep D i y =
    l.rem D 1 x * lift D y + l.rep D 1 x * l.rem D i y by
      unfold rem; rw [sub_mul, mul_sub, sub_add_sub_cancel]]
  refine Deep.add
    (((hx.rem_off l hb).union (hx.rem_high l)).mul hc fun P Q h => ?_)
    ((hx.high_off l hb).mul ((hy.rem_off l hc).union (hy.rem_high l)) fun P Q h => ?_)
  · by_cases hp : P ∈ off b
    · exact Or.inl (Or.inl hp)
    by_cases hq : Q ∈ off c
    · exact Or.inr hq
    exact Or.inl (Or.inr (pin hy.pos hik h hp hq).1)
  · by_cases hp : P ∈ off b
    · exact Or.inl hp
    by_cases hq : Q ∈ off c
    · exact Or.inr (Or.inl hq)
    exact Or.inr (Or.inr (pin hy.pos hik h hp hq).2)

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent
end
end
end

theorem solution : type_of% @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.product_high_q846_oai := @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.product_high_q846_oai
